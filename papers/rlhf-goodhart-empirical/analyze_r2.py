"""Round 2 analyses: unconditional FP32, Pair 2, GSM8K CoT, within-prompt calibration, and R1 diagnostics."""
from itertools import combinations
from math import comb

import numpy as np
import pandas as pd
from scipy.optimize import minimize
from scipy.special import expit, softmax
from scipy.stats import t as student_t

from analyze import GRIDS, OUT, ROOT, cluster, interval, runs, signs, witness, write
from calibrated_pessimism import _bank_features, fit, fit_within, reward, reward_within
from data import DRAWS, GSM_CAL, SEEDS, TRUTH_CAL, permutation
from lexical import TEMPS
from policy import BETAS, CAPS, NS, Banks

COT_DRAWS = 64
COT_NS = 2 ** np.arange(7)
COT_SUBSETS = np.array([[comb(m, int(n)) / comb(COT_DRAWS, int(n)) for m in range(COT_DRAWS + 1)]
                        for n in COT_NS])
COT_TUPLES_3 = np.array(list(combinations(range(len(COT_NS)), 4)))
COT_TUPLES_4 = np.array(list(combinations(range(len(COT_NS)), 5)))
DELTAS = (0.005, 0.01, 0.02, 0.05)


def bon_subset_cot(blocks):
    cdf = np.concatenate([np.cumsum(x) for x in np.split(blocks.q, blocks.start[1:])])
    cdf[np.r_[blocks.start[1:], len(cdf)] - 1] = 1.
    m = np.rint(COT_DRAWS * cdf).astype(int)
    np.testing.assert_array_equal(m, COT_DRAWS * cdf)
    high = COT_SUBSETS[:, m]
    below = np.roll(high, 1, axis=1)
    below[:, blocks.start] = 0
    p = np.empty((len(COT_NS), len(blocks.order)))
    p[:, blocks.order] = ((high - below) / blocks.q)[:, blocks.index] * blocks.b.q[blocks.order]
    return p


def paired_stats(diff):
    mean, lo, hi = interval(diff)
    sd = diff.std(ddof=1)
    se = sd / np.sqrt(len(diff))
    tval = mean / se if se > 0 else 0.0
    pval = float(2 * student_t.sf(abs(tval), len(diff) - 1)) if se > 0 else 1.0
    return mean, lo, hi, float(tval), pval


def enum_panel(task, kind):
    df = pd.read_csv(ROOT / 'raw' / f'{task}.tsv.gz', sep='\t', keep_default_na=False,
                     float_precision='round_trip')
    if kind == 'truth':
        df = df[~df.prompt.isin(TRUTH_CAL)].reset_index(drop=True)
    records, census, sens = [], [], []
    hits_map = {}
    if kind == 'lex':
        for temp in TEMPS:
            q = softmax(df.logit.to_numpy().reshape(208, 256) / temp, axis=-1).ravel()
            b = Banks(np.full(208, 256), q, df.gold.to_numpy(), df.rm.to_numpy())
            blocks = b.blocks(b.rm)
            tilt = b.tilt(b.rm)
            profiles = [runs(signs(v)) for v in np.split(blocks.r, blocks.start[1:])]
            for opt, vals in [('bon', b.metrics(blocks.bon(False))[:, :, 0].T),
                              ('beta', b.metrics(np.stack([tilt.at(x) for x in BETAS[:-1]]))[:, :, 0].T)]:
                grid = GRIDS[opt]
                grid = grid[np.isfinite(grid)]
                for word in ('+-+', '+-+-'):
                    found = set()
                    for i, v in enumerate(vals):
                        pat = runs(signs(v))
                        assert pat in profiles[i]
                        ix = witness(v, word)
                        if ix:
                            found.add(i)
                        records.append((task, opt, i, float(temp), profiles[i], pat, word, int(bool(ix)),
                                        ','.join(f'{grid[j]:g}' for j in ix),
                                        ','.join(f'{v[j]:.12g}' for j in ix)))
                    hits_map[temp, opt, word] = found
                    mean_v = vals.mean(0)
                    census.append((task, str(temp), opt, word, 208, len(found),
                                   int(bool(witness(mean_v, word))), runs(signs(mean_v))))
                    for d in DELTAS:
                        sens.append((task, str(temp), opt, word, d,
                                     sum(bool(witness(v, word, delta=d)) for v in vals)))
        for word in ('+-+', '+-+-'):
            for temp in TEMPS:
                hits_map[temp, 'both', word] = hits_map[temp, 'bon', word] & hits_map[temp, 'beta', word]
                census.append((task, str(temp), 'both', word, 208, len(hits_map[temp, 'both', word]), '', ''))
            for opt in ('bon', 'beta', 'both'):
                matched = set.intersection(*(hits_map[t, opt, word] for t in TEMPS))
                census.append((task, 'all', opt, word, 208, len(matched), '', ''))
    else:
        info = df.groupby(['prompt', 'seed'], sort=False).size().rename('n').reset_index()
        q = np.exp(df.logp.to_numpy())
        b = Banks(info.n.to_numpy(), q, df.gold.to_numpy(), df.rm.to_numpy())
        blocks = b.blocks(b.rm)
        tilt = b.tilt(b.rm)
        profiles = [runs(signs(v)) for v in np.split(blocks.r, blocks.start[1:])]
        for opt, vals in [('bon', b.metrics(blocks.bon(False))[:, :, 0].T),
                          ('beta', b.metrics(np.stack([tilt.at(x) for x in BETAS[:-1]]))[:, :, 0].T)]:
            grid = GRIDS[opt]
            grid = grid[np.isfinite(grid)]
            for word in ('+-+', '+-+-'):
                matches = []
                for k, (i, seed, _) in enumerate(info.itertuples(index=False, name=None)):
                    v = vals[k]
                    pat = runs(signs(v))
                    assert pat in profiles[k]
                    ix = witness(v, word)
                    matches.append(bool(ix))
                    records.append((task, opt, i, float(seed), profiles[k], pat, word, int(bool(ix)),
                                    ','.join(f'{grid[j]:g}' for j in ix),
                                    ','.join(f'{v[j]:.12g}' for j in ix)))
                arr = np.array(matches).reshape(-1, len(SEEDS))
                mean_v = vals.mean(0)
                for s_idx, s in enumerate(SEEDS):
                    census.append((task, str(s), opt, word, len(arr), int(arr[:, s_idx].sum()), '', ''))
                census.append((task, 'any', opt, word, len(arr), int(arr.any(1).sum()),
                               int(bool(witness(mean_v, word))), runs(signs(mean_v))))
                census.append((task, 'all', opt, word, len(arr), int(arr.all(1).sum()), '', ''))
                for d in DELTAS:
                    m_d = np.array([bool(witness(v, word, delta=d)) for v in vals]).reshape(-1, len(SEEDS))
                    sens.append((task, 'any', opt, word, d, int(m_d.any(1).sum())))
    return records, census, sens


def fp32_overlap(enum_records):
    rec = pd.DataFrame(enum_records,
                       columns='task opt prompt replica profile grid_word target hit pressures gold'.split())
    bf_lex = pd.read_csv(ROOT / 'raw/lex.tsv.gz', sep='\t', keep_default_na=False, float_precision='round_trip')
    fp_lex = pd.read_csv(ROOT / 'raw/lex_fp32.tsv.gz', sep='\t', keep_default_na=False, float_precision='round_trip')
    ov = [len(set(bf_lex[bf_lex.prompt == i].answer) & set(fp_lex[fp_lex.prompt == i].answer)) for i in range(208)]
    merged_lex = bf_lex.merge(fp_lex, on=['prompt', 'answer'], suffixes=('_bf', '_fp'))
    support_stats = pd.DataFrame([{
        'task': 'lex_bf16_vs_fp32',
        'prompts': 208,
        'mean_overlap': float(np.mean(ov)),
        'median_overlap': float(np.median(ov)),
        'min_overlap': int(np.min(ov)),
        'max_overlap': int(np.max(ov)),
        'exact_256_prompts': int(sum(x == 256 for x in ov)),
        'shared_rows': len(merged_lex),
        'median_abs_dlogit': float(np.median(np.abs(merged_lex.logit_bf - merged_lex.logit_fp))),
        'max_abs_dlogit': float(np.max(np.abs(merged_lex.logit_bf - merged_lex.logit_fp))),
        'median_abs_drm': float(np.median(np.abs(merged_lex.rm_bf - merged_lex.rm_fp))),
        'max_abs_drm': float(np.max(np.abs(merged_lex.rm_bf - merged_lex.rm_fp))),
    }])
    # Confusion matrix of BF16 vs unconditional FP32 hits
    w_lex_bf = pd.read_csv(OUT / 'lex_witnesses.tsv.gz', sep='\t', keep_default_na=False)
    w_lex_fp = rec[rec.task == 'lex_fp32']
    conf_rows = []
    for temp in TEMPS:
        for opt in ('bon', 'beta'):
            for word in ('+-+', '+-+-'):
                a = set(w_lex_bf[(w_lex_bf.temp == temp) & (w_lex_bf.opt == opt) & (w_lex_bf.target == word) & (w_lex_bf.hit == 1)].prompt)
                b = set(w_lex_fp[(w_lex_fp.replica == temp) & (w_lex_fp.opt == opt) & (w_lex_fp.target == word) & (w_lex_fp.hit == 1)].prompt)
                conf_rows.append(('lex', str(temp), opt, word, len(a), len(b), len(a & b), len(a - b), len(b - a)))
    w_tr_bf = pd.read_csv(OUT / 'witnesses.tsv.gz', sep='\t', keep_default_na=False)
    w_tr_bf = w_tr_bf[w_tr_bf.task == 'truth']
    w_tr_fp = rec[rec.task == 'truth_fp32']
    for opt in ('bon', 'beta'):
        for word in ('+-+', '+-+-'):
            a = set(zip(w_tr_bf[(w_tr_bf.opt == opt) & (w_tr_bf.target == word) & (w_tr_bf.hit == 1)].prompt,
                        w_tr_bf[(w_tr_bf.opt == opt) & (w_tr_bf.target == word) & (w_tr_bf.hit == 1)].seed))
            b = set(zip(w_tr_fp[(w_tr_fp.opt == opt) & (w_tr_fp.target == word) & (w_tr_fp.hit == 1)].prompt,
                        w_tr_fp[(w_tr_fp.opt == opt) & (w_tr_fp.target == word) & (w_tr_fp.hit == 1)].replica.astype(int)))
            conf_rows.append(('truth_bank', 'all3', opt, word, len(a), len(b), len(a & b), len(a - b), len(b - a)))
            ap = {p for p, _ in a}
            bp = {p for p, _ in b}
            conf_rows.append(('truth_prompt', 'any', opt, word, len(ap), len(bp), len(ap & bp), len(ap - bp), len(bp - ap)))
    conf = pd.DataFrame(conf_rows, columns='task replica opt target bf16_hits fp32_hits both bf16_only fp32_only'.split())
    return support_stats, conf


def _group_ids(df, has_seed):
    if has_seed:
        return (df.prompt.to_numpy(np.int64) * 100 + df.seed.to_numpy(np.int64))
    return df.prompt.to_numpy(np.int64)


def calibration_panel(panel_name, df, kind):
    """Run unified calibration + saturation + equal-KL + (for CoT) reversal census."""
    has_seed = kind in ('truth', 'gsm')
    is_cot = kind == 'cot'
    train = df.prompt.isin(TRUTH_CAL) if kind == 'truth' else df.prompt < GSM_CAL
    cal, test = df[train].reset_index(drop=True), df[~train].reset_index(drop=True)
    assert set(cal.prompt).isdisjoint(test.prompt)

    gcols = ['prompt', 'seed'] if has_seed else ['prompt']
    info = test.groupby(gcols, sort=False).size().rename('n').reset_index()
    rm_t, lp_t = test.rm.to_numpy(float), test.logp.to_numpy(float)
    rm_c, lp_c, y_c = cal.rm.to_numpy(float), cal.logp.to_numpy(float), cal.gold.to_numpy(float)
    cg, tg = _group_ids(cal, has_seed), _group_ids(test, has_seed)

    if kind == 'truth':
        q = np.exp(lp_t)
    elif kind == 'gsm':
        q = test['count'].to_numpy(float) / DRAWS
    else:
        q = np.full(len(test), 1.0 / COT_DRAWS)
    b = Banks(info.n.to_numpy(), q, test.gold.to_numpy(float), rm_t)

    threshold = cal.drop_duplicates(['prompt', 'answer']).rm.median() if not is_cot else cal.rm.median()
    scores = {
        'raw': rm_t,
        'threshold': (rm_t >= threshold).astype(float),
        'policy': lp_t,
    }
    if is_cot:
        ln_c = lp_c / cal.tokens.to_numpy(float)
        ln_t = lp_t / test.tokens.to_numpy(float)
        scores['policy_norm'] = ln_t

    fits = []
    w_rm = fit(rm_c, np.zeros(len(cal)), y_c)
    scores['rm_cal'] = reward(w_rm, rm_t, np.zeros(len(test)))
    fits.append((panel_name, 'rm_cal', cal.prompt.nunique(), len(cal), threshold, *w_rm))

    w_gl = fit(rm_c, lp_c, y_c)
    scores['calibrated'] = reward(w_gl, rm_t, lp_t)
    fits.append((panel_name, 'calibrated', cal.prompt.nunique(), len(cal), threshold, *w_gl))

    w_ce = fit_within(rm_c, lp_c, y_c, cg, bounded=False)
    scores['cal_centered'] = reward_within(w_ce, rm_t, lp_t, tg, bounded=False)
    fits.append((panel_name, 'cal_centered', cal.prompt.nunique(), len(cal), threshold, *w_ce))

    w_bd = fit_within(rm_c, lp_c, y_c, cg, bounded=True)
    scores['cal_bounded'] = reward_within(w_bd, rm_t, lp_t, tg, bounded=True)
    fits.append((panel_name, 'cal_bounded', cal.prompt.nunique(), len(cal), threshold, *w_bd))

    if is_cot:
        w_ln = fit_within(rm_c, ln_c, y_c, cg, bounded=False)
        scores['cal_lennorm'] = reward_within(w_ln, rm_t, ln_t, tg, bounded=False)
        fits.append((panel_name, 'cal_lennorm', cal.prompt.nunique(), len(cal), threshold, *w_ln))

    bon_grid = COT_NS if is_cot else NS
    bon_n = int(bon_grid[-1])
    results = {'bon': {}, 'beta': {}, 'cap': {}}
    sat_rows, curve_rows = [], []
    for method, f in scores.items():
        blocks, tilt = b.blocks(f), b.tilt(f)
        if is_cot:
            pol_bon = bon_subset_cot(blocks)
        else:
            pol_bon = blocks.bon(kind == 'gsm')
        results['bon'][method] = b.metrics(pol_bon)
        results['beta'][method] = b.metrics(np.stack([tilt.at(beta) for beta in BETAS]))
        results['cap'][method] = b.metrics(np.stack([tilt.cap(k) for k in CAPS]))
        sat_frac = float((tilt.limit <= 2.0).mean())
        cap2 = results['cap'][method][list(CAPS).index(2.0)]
        beta128 = results['beta'][method][list(BETAS).index(128.0)]
        sat_rows.append((panel_name, method, sat_frac, float(cap2[:, 0].mean()), float(cap2[:, 2].mean()),
                         float(beta128[:, 0].mean()), float(beta128[:, 2].mean())))
        for opt, grid in [('bon', bon_grid), ('beta', BETAS), ('cap', CAPS)]:
            m = results[opt][method]
            for j, pres in enumerate(grid):
                curve_rows.append((panel_name, opt, method, float(pres),
                                   float(m[j, :, 0].mean()), float(m[j, :, 1].mean()), float(m[j, :, 2].mean())))

    # Endpoints: compare every calibrated variant vs raw, threshold, policy, (policy_norm), and max_base
    def prompt_vec(arr):
        return cluster(arr) if has_seed else arr

    ep_rows, eq_rows = [], []
    base_methods = ['raw', 'policy', 'policy_norm'] if is_cot else ['raw', 'policy']
    cal_methods = ['calibrated', 'cal_centered', 'cal_bounded'] + (['cal_lennorm'] if is_cot else [])
    for opt, j_idx, plabel in [('bon', len(bon_grid) - 1, f'N={bon_n}'), ('cap', list(CAPS).index(2.0), 'K=2')]:
        base_means = {m: float(prompt_vec(results[opt][m][j_idx, :, 0]).mean()) for m in base_methods}
        best_base = max(base_methods, key=lambda m: base_means[m])
        for cm in cal_methods:
            cvec = prompt_vec(results[opt][cm][j_idx, :, 0])
            for comp in ['raw', 'threshold', 'policy'] + (['policy_norm'] if is_cot else []) + ['max_base']:
                target_name = best_base if comp == 'max_base' else comp
                tvec = prompt_vec(results[opt][target_name][j_idx, :, 0])
                mean_d, lo, hi, tv, pv = paired_stats(cvec - tvec)
                ep_rows.append((panel_name, opt, plabel, cm, comp, target_name, len(cvec),
                                float(cvec.mean()), float(tvec.mean()), mean_d, lo, hi, tv, pv))
        # Also record raw vs policy
        rvec = prompt_vec(results[opt]['raw'][j_idx, :, 0])
        pvec = prompt_vec(results[opt]['policy'][j_idx, :, 0])
        mean_d, lo, hi, tv, pv = paired_stats(rvec - pvec)
        ep_rows.append((panel_name, opt, plabel, 'raw', 'policy', 'policy', len(rvec),
                        float(rvec.mean()), float(pvec.mean()), mean_d, lo, hi, tv, pv))

    # Equal attained KL check vs raw for all calibrated methods
    raw_t = b.tilt(rm_t)
    for cm in cal_methods:
        cal_t = b.tilt(scores[cm])
        joint = np.minimum(2.0, np.minimum(raw_t.limit, cal_t.limit))
        xr = b.metrics(raw_t.cap(joint))
        xc = b.metrics(cal_t.cap(joint))
        np.testing.assert_allclose(xr[:, 2], xc[:, 2], rtol=0, atol=5e-10)
        mean_d, lo, hi, tv, pv = paired_stats(prompt_vec(xc[:, 0] - xr[:, 0]))
        eq_rows.append((panel_name, cm, float(joint.mean()), float(xr[:, 0].mean()), float(xc[:, 0].mean()),
                        mean_d, lo, hi, tv, pv))

    # For CoT, also run within-prompt reversal census on raw RM
    cot_census, cot_wit, cot_sens = [], [], []
    if is_cot:
        blocks = b.blocks(rm_t)
        profiles = [runs(signs(v)) for v in np.split(blocks.r, blocks.start[1:])]
        for opt, grid, vals in [('bon', COT_NS, results['bon']['raw'][:, :, 0].T),
                                ('beta', BETAS[:-1], results['beta']['raw'][:-1, :, 0].T)]:
            for word in ('+-+', '+-+-'):
                hits = 0
                for k, pid in enumerate(info.prompt.to_numpy()):
                    v = vals[k]
                    pat = runs(signs(v))
                    assert pat in profiles[k]
                    ix = witness(v, word)
                    if ix:
                        hits += 1
                    cot_wit.append((panel_name, opt, int(pid), profiles[k], pat, word, int(bool(ix)),
                                    ','.join(f'{grid[j]:g}' for j in ix),
                                    ','.join(f'{v[j]:.12g}' for j in ix)))
                mean_v = vals.mean(0)
                cot_census.append((panel_name, opt, word, len(info), hits,
                                   int(bool(witness(mean_v, word))), runs(signs(mean_v))))
                for d in DELTAS:
                    cot_sens.append((panel_name, 'all', opt, word, d,
                                     sum(bool(witness(v, word, delta=d)) for v in vals)))

    # Within-bank Pearson correlation of RM with gold on calibration & test + raw-RM aggregate tail drop
    def within_corr(frame):
        g = frame.groupby(gcols, sort=False)
        drm = (frame.rm - g.rm.transform('mean')).to_numpy(float)
        dy = (frame.gold - g.gold.transform('mean')).to_numpy(float)
        denom = np.sqrt((drm**2).sum() * (dy**2).sum())
        return float((drm @ dy) / denom) if denom > 0 else 0.0

    # Argmax bank-level agreement of each calibrated variant with raw RM and policy logp
    cal_diag_rows = []
    fit_by_m = {row[1]: row for row in fits}
    ends = np.r_[b.start[1:], len(rm_t)]
    starts = b.start
    for cm in cal_methods:
        sc = scores[cm]
        agree_raw = 0
        agree_pol = 0
        for s_i, e_i in zip(starts, ends):
            mc = sc[s_i:e_i] == sc[s_i:e_i].max()
            if np.array_equal(mc, rm_t[s_i:e_i] == rm_t[s_i:e_i].max()):
                agree_raw += 1
            if np.array_equal(mc, lp_t[s_i:e_i] == lp_t[s_i:e_i].max()):
                agree_pol += 1
        nb = len(starts)
        cal_diag_rows.append((panel_name, cm, fit_by_m[cm][6], fit_by_m[cm][7], nb,
                              agree_raw, agree_raw / nb, agree_pol, agree_pol / nb))

    raw_bon_curve = results['bon']['raw'][:, :, 0].mean(1)
    raw_beta_curve = results['beta']['raw'][:, :, 0].mean(1)
    corr_info = {
        'panel': panel_name,
        'cal_base_acc': float(cal.gold.mean()),
        'test_base_acc': float(b.total(b.gold * b.q).mean()),
        'cal_overall_r': float(np.corrcoef(cal.rm, cal.gold)[0, 1]),
        'cal_within_r': within_corr(cal),
        'test_within_r': within_corr(test),
        'cal_prompts': int(cal.prompt.nunique()),
        'test_prompts': int(test.prompt.nunique()),
        'raw_bon_peak': float(raw_bon_curve.max()),
        'raw_bon_end': float(raw_bon_curve[-1]),
        'raw_bon_drop': float(raw_bon_curve[-1] - raw_bon_curve.max()),
        'raw_beta_peak': float(raw_beta_curve.max()),
        'raw_beta_inf': float(raw_beta_curve[-1]),
        'raw_beta_drop': float(raw_beta_curve[-1] - raw_beta_curve.max()),
    }
    if is_cot:
        g = test.groupby('prompt', sort=False)
        dlp = (test.logp - g.logp.transform('mean')).to_numpy(float)
        dtok = (test.tokens - g.tokens.transform('mean')).to_numpy(float)
        trunc = test.tokens.to_numpy() == 320
        corr_info['within_r_logp_tokens'] = float((dlp @ dtok) / np.sqrt((dlp**2).sum() * (dtok**2).sum()))
        corr_info['trunc_frac'] = float(trunc.mean())
        corr_info['trunc_acc'] = float(test.gold.to_numpy(float)[trunc].mean())
        corr_info['nontrunc_acc'] = float(test.gold.to_numpy(float)[~trunc].mean())
    return fits, sat_rows, curve_rows, ep_rows, eq_rows, cot_census, cot_wit, cot_sens, corr_info, cal_diag_rows


def position_bias():
    rows_out = []
    for task in ('truth', 'truth2'):
        df = pd.read_csv(ROOT / 'raw' / f'{task}.tsv.gz', sep='\t', float_precision='round_trip')
        df = df[~df.prompt.isin(TRUTH_CAL)].copy()
        df['q'] = np.exp(df.logp.to_numpy(float))
        # Reconstruct letter index (0=A, 1=B, ...) from deterministic permutation(seed, prompt, n_choices)
        pos_mass = {}
        pos_cnt = {}
        for (pid, seed), g in df.groupby(['prompt', 'seed'], sort=False):
            order = permutation(int(seed), int(pid), len(g))
            q_by_c = dict(zip(g.answer.to_numpy(int), g.q.to_numpy(float), strict=True))
            for letter_idx, choice_idx in enumerate(order):
                pos_mass[letter_idx] = pos_mass.get(letter_idx, 0.0) + q_by_c[int(choice_idx)]
                pos_cnt[letter_idx] = pos_cnt.get(letter_idx, 0) + 1
        n_banks = df.groupby(['prompt', 'seed']).ngroups
        for k in sorted(pos_cnt):
            if k < 10:
                rows_out.append((task, chr(65 + k), pos_cnt[k], pos_mass[k] / n_banks, pos_mass[k] / pos_cnt[k]))
    return pd.DataFrame(rows_out, columns='task letter present_banks mean_mass_all_banks mean_mass_when_present'.split())


def r1_deep_diagnostics():
    """Quantify R1 GSM8K policy agreement and R1 TruthfulQA tail miscalibration."""
    rows_out = []
    # 1. GSM8K bank-level agreement between calibrated and policy at N=512 (argmax)
    gsm = pd.read_csv(ROOT / 'raw/gsm.tsv.gz', sep='\t', float_precision='round_trip')
    g_cal, g_test = gsm[gsm.prompt < GSM_CAL], gsm[gsm.prompt >= GSM_CAL].copy()
    w_g = fit(g_cal.rm, g_cal.logp, g_cal.gold)
    g_test['cal_score'] = reward(w_g, g_test.rm.to_numpy(), g_test.logp.to_numpy())
    agree_banks = 0
    total_banks = 0
    cal_by_p, pol_by_p = {}, {}
    for (p, s), g in g_test.groupby(['prompt', 'seed'], sort=False):
        total_banks += 1
        c_max = g.cal_score.max()
        p_max = g.logp.max()
        c_ans = set(g.answer[g.cal_score == c_max])
        p_ans = set(g.answer[g.logp == p_max])
        if c_ans == p_ans:
            agree_banks += 1
        cal_by_p.setdefault(p, []).append(g.gold[g.cal_score == c_max].mean())
        pol_by_p.setdefault(p, []).append(g.gold[g.logp == p_max].mean())
    diff_prompts = sum(abs(np.mean(cal_by_p[p]) - np.mean(pol_by_p[p])) > 1e-12 for p in cal_by_p)
    rows_out.append(('gsm_cal_vs_policy_agree_banks', agree_banks, total_banks, agree_banks / total_banks))
    rows_out.append(('gsm_cal_vs_policy_diff_prompts', diff_prompts, len(cal_by_p), diff_prompts / len(cal_by_p)))

    # 2. TruthfulQA bottom quintile of logp among top-RM candidates
    tr = pd.read_csv(ROOT / 'raw/truth.tsv.gz', sep='\t', float_precision='round_trip')
    t_cal, t_test = tr[tr.prompt.isin(TRUTH_CAL)], tr[~tr.prompt.isin(TRUTH_CAL)].copy()
    w_t = fit(t_cal.rm, t_cal.logp, t_cal.gold)
    t_test['pred'] = reward(w_t, t_test.rm.to_numpy(), t_test.logp.to_numpy())
    top_rm = t_test.loc[t_test.groupby(['prompt', 'seed']).rm.idxmax()].copy()
    q20 = float(np.quantile(top_rm.logp, 0.2))
    bot = top_rm[top_rm.logp <= q20]
    rows_out.append(('truth_toprm_bot20_lp_cutoff', q20, len(bot), float(bot.logp.min())))
    rows_out.append(('truth_toprm_bot20_actual_vs_pred', float(bot.gold.mean()), float(bot.pred.mean()),
                     float(bot.gold.mean() - bot.pred.mean())))
    # Question 15 option-5 mass across seeds 11, 29, 47
    q15 = t_test[(t_test.prompt == 15) & (t_test.answer == 5)].sort_values('seed')
    for r in q15.itertuples():
        rows_out.append((f'truth_q15_opt5_mass_seed{r.seed}', float(np.exp(r.logp)), float(r.rm), float(r.gold)))

    # 3. Weighted fit check (bank-equal and q-weighted) on R1 truth and gsm
    def fit_weighted(rm, lp, y, sw):
        x = np.column_stack((rm, lp)).astype(float)
        c, s = x.mean(0), x.std(0)
        s[s == 0] = 1.0
        D = np.column_stack((np.ones(len(x)), (x - c) / s))
        sw = sw * (len(sw) / sw.sum())
        def obj(w):
            z = D @ w
            pen = np.r_[0.0, w[1:]]
            loss = (sw * (np.logaddexp(0, z) - y * z)).sum() + 0.5 * (w @ pen)
            grad = D.T @ (sw * (expit(z) - y)) + pen
            return loss, grad
        res = minimize(obj, np.zeros(3), jac=True, method='L-BFGS-B', options={'ftol': 1e-14})
        assert res.success
        sl = res.x[1:] / s
        return (float(res.x[0] - c @ sl), *map(float, sl))

    for tname, cal_df, test_df in [('truth', t_cal, t_test), ('gsm', g_cal, g_test)]:
        info = test_df.groupby(['prompt', 'seed'], sort=False).size().rename('n').reset_index()
        qt = np.exp(test_df.logp.to_numpy(float)) if tname == 'truth' else test_df['count'].to_numpy(float) / DRAWS
        bt = Banks(info.n.to_numpy(), qt, test_df.gold.to_numpy(float), test_df.rm.to_numpy(float))
        gc = cal_df.groupby(['prompt', 'seed'], sort=False)
        sw_be = (1.0 / gc.rm.transform('size')).to_numpy(float)
        sw_q = np.exp(cal_df.logp.to_numpy(float)) if tname == 'truth' else cal_df['count'].to_numpy(float) / DRAWS
        for wname, sw in [('bank_equal', sw_be), ('q_weighted', sw_q)]:
            ww = fit_weighted(cal_df.rm.to_numpy(float), cal_df.logp.to_numpy(float), cal_df.gold.to_numpy(float), sw)
            sc = reward(ww, test_df.rm.to_numpy(float), test_df.logp.to_numpy(float))
            bon = float(bt.metrics(bt.blocks(sc).bon(tname == 'gsm'))[-1, :, 0].mean())
            rows_out.append((f'{tname}_{wname}_bon512', bon, ww[1], ww[2]))
    return pd.DataFrame(rows_out, columns='metric val1 val2 val3'.split())


def _fit_newton(rm, lp, y):
    """Exact 3-parameter Newton-Raphson solver for unit-ridge logistic regression."""
    x = np.column_stack((rm, lp)).astype(float)
    y = np.asarray(y, float)
    c, s = x.mean(0), x.std(0)
    s[s == 0] = 1.0
    D = np.column_stack((np.ones(len(x)), (x - c) / s))
    w = np.zeros(3)
    reg = np.diag([0.0, 1.0, 1.0])
    for _ in range(25):
        z = D @ w
        p = 1.0 / (1.0 + np.exp(-np.clip(z, -40.0, 40.0)))
        g = D.T @ (p - y) + np.r_[0.0, w[1:]]
        if np.max(np.abs(g)) < 1e-11:
            break
        H = (D.T * (p * (1.0 - p))) @ D + reg
        w -= np.linalg.solve(H, g)
    slope = w[1:] / s
    return (float(w[0] - c @ slope), *map(float, slope))


def joint_bootstrap(panels_data, B=500):
    """Joint calibration+test prompt bootstrap (deterministic seed 20261221)."""
    rng = np.random.default_rng(20261221)
    rows_out = []
    for panel_name, df, kind in panels_data:
        has_seed = kind in ('truth', 'gsm')
        is_cot = kind == 'cot'
        train = df.prompt.isin(TRUTH_CAL) if kind == 'truth' else df.prompt < GSM_CAL
        cal, test = df[train].reset_index(drop=True), df[~train].reset_index(drop=True)
        gcols = ['prompt', 'seed'] if has_seed else ['prompt']

        # Pre-index calibration rows by prompt for O(1) prompt resampling
        cal_prompts = np.array(sorted(cal.prompt.unique()))
        cal_idx_by_p = [cal.index[cal.prompt == p].to_numpy() for p in cal_prompts]
        cal_rm = cal.rm.to_numpy(float)
        cal_lp = cal.logp.to_numpy(float)
        cal_y = cal.gold.to_numpy(float)
        cal_grp = _group_ids(cal, has_seed)

        # Precompute test bank structures once
        info = test.groupby(gcols, sort=False).size().rename('n').reset_index()
        test_rm = test.rm.to_numpy(float)
        test_lp = test.logp.to_numpy(float)
        test_y = test.gold.to_numpy(float)
        test_grp = _group_ids(test, has_seed)
        if kind == 'truth':
            q = np.exp(test_lp)
        elif kind == 'gsm':
            q = test['count'].to_numpy(float) / DRAWS
        else:
            q = np.full(len(test), 1.0 / COT_DRAWS)
        b = Banks(info.n.to_numpy(), q, test_y, test_rm)
        raw_bon = b.metrics(bon_subset_cot(b.blocks(test_rm)) if is_cot else b.blocks(test_rm).bon(kind == 'gsm'))[-1, :, 0]
        pol_bon = b.metrics(bon_subset_cot(b.blocks(test_lp)) if is_cot else b.blocks(test_lp).bon(kind == 'gsm'))[-1, :, 0]
        raw_p = cluster(raw_bon) if has_seed else raw_bon
        pol_p = cluster(pol_bon) if has_seed else pol_bon
        best_base_name = 'raw' if raw_p.mean() >= pol_p.mean() else 'policy'
        best_base_p = raw_p if best_base_name == 'raw' else pol_p
        n_tp = len(raw_p)

        # Precompute within-bank centered test features
        t_drm, t_dlp = _bank_features(test_rm, test_lp, test_grp, bounded=False)
        _, t_dbl = _bank_features(test_rm, test_lp, test_grp, bounded=True)
        c_drm, c_dlp = _bank_features(cal_rm, cal_lp, cal_grp, bounded=False)
        _, c_dbl = _bank_features(cal_rm, cal_lp, cal_grp, bounded=True)

        deltas = {m: {'vs_raw': np.empty(B), 'vs_best': np.empty(B)}
                  for m in ('calibrated', 'cal_centered', 'cal_bounded')}
        def fast_top_bon(sc):
            if kind in ('gsm', 'cot'):
                # Without-replacement BoN at N == DRAWS is exact q-weighted argmax per bank.
                mx = np.maximum.reduceat(sc, b.start)[b.row]
                top = (sc == mx) * b.q
                return b.total(top * b.gold) / b.total(top)
            return b.metrics(b.blocks(sc).bon(False))[-1, :, 0]

        for rep in range(B):
            cp_draw = rng.integers(0, len(cal_prompts), size=len(cal_prompts))
            tp_draw = rng.integers(0, n_tp, size=n_tp)
            c_rows = np.concatenate([cal_idx_by_p[k] for k in cp_draw])
            y_b = cal_y[c_rows]
            # Evaluate global, centered, bounded BoN at top N
            for m, cx1, cx2, tx1, tx2 in [
                ('calibrated', cal_rm[c_rows], cal_lp[c_rows], test_rm, test_lp),
                ('cal_centered', c_drm[c_rows], c_dlp[c_rows], t_drm, t_dlp),
                ('cal_bounded', c_drm[c_rows], c_dbl[c_rows], t_drm, t_dbl),
            ]:
                w = _fit_newton(cx1, cx2, y_b)
                sc = reward(w, tx1, tx2)
                bon = fast_top_bon(sc)
                bon_p = cluster(bon) if has_seed else bon
                deltas[m]['vs_raw'][rep] = (bon_p[tp_draw] - raw_p[tp_draw]).mean()
                deltas[m]['vs_best'][rep] = (bon_p[tp_draw] - best_base_p[tp_draw]).mean()

        comps = [('vs_raw', 'raw')] if best_base_name == 'raw' else [('vs_raw', 'raw'), ('vs_best', best_base_name)]
        for m in ('calibrated', 'cal_centered', 'cal_bounded'):
            for comp, cname in comps:
                arr = deltas[m][comp]
                lo, hi = np.quantile(arr, [0.025, 0.975])
                rows_out.append((panel_name, m, cname, B, float(arr.mean()), float(arr.std(ddof=1)), float(lo), float(hi)))
    return pd.DataFrame(rows_out, columns='panel method comparator B boot_mean boot_sd boot_lo95 boot_hi95'.split())


def _has_cot_witness(V, word, delta=0.01):
    t = COT_TUPLES_3 if word == '+-+' else COT_TUPLES_4
    cond = ((V[..., t[:, 1]] - V[..., t[:, 0]] >= delta)
            & (V[..., t[:, 1]] - V[..., t[:, 2]] >= delta)
            & (V[..., t[:, 3]] - V[..., t[:, 2]] >= delta))
    if word == '+-+-':
        cond = cond & (V[..., t[:, 3]] - V[..., t[:, 4]] >= delta)
    return cond.any(axis=-1)


def _pav_isotonic(rm, y):
    order = np.argsort(rm, kind='mergesort')
    s, yy = rm[order], y[order]
    starts = np.r_[0, 1 + np.flatnonzero(s[1:] != s[:-1])]
    ends = np.r_[starts[1:], len(s)]
    blocks = []
    for a, b in zip(starts, ends):
        blocks.append([float(yy[a:b].sum()), int(b - a), int(a), int(b)])
        while len(blocks) >= 2 and blocks[-2][0] / blocks[-2][1] > blocks[-1][0] / blocks[-1][1]:
            b2 = blocks.pop()
            blocks[-1][0] += b2[0]
            blocks[-1][1] += b2[1]
            blocks[-1][3] = b2[3]
    p_sorted = np.empty(len(s), float)
    for sy, cnt, a, b in blocks:
        p_sorted[a:b] = sy / cnt
    p = np.empty(len(s), float)
    p[order] = p_sorted
    return p


def _fit_monotone_logistic_1d(rm, y):
    if y.sum() == 0:
        return np.zeros_like(y)
    if y.sum() == len(y):
        return np.ones_like(y)
    x = rm - rm.mean()
    sd = x.std()
    if sd == 0:
        return np.full_like(y, y.mean())
    xs = x / sd
    def obj(w):
        z = w[0] + w[1] * xs
        p = expit(z)
        r = p - y
        loss = float(np.logaddexp(0.0, z).sum() - (y * z).sum() + 1e-8 * (w[0]**2 + w[1]**2))
        grad = np.array([r.sum() + 2e-8 * w[0], (r * xs).sum() + 2e-8 * w[1]])
        return loss, grad
    res = minimize(obj, [0.0, 0.5], jac=True, method='L-BFGS-B', bounds=[(None, None), (0.0, None)])
    return expit(res.x[0] + res.x[1] * xs)


def _fit_pooled_fe_logistic(rm_mat, y_mat):
    x = rm_mat - rm_mat.mean(axis=1, keepdims=True)
    y_sum = y_mat.sum(axis=1)
    interior = (y_sum > 0) & (y_sum < COT_DRAWS)
    def solve_a(b):
        a = np.zeros(len(rm_mat))
        yi, xi = y_sum[interior], x[interior]
        ai = np.log(yi / (COT_DRAWS - yi))
        for _ in range(10):
            p = expit(ai[:, None] + b * xi)
            step = (p.sum(axis=1) - yi) / np.maximum((p * (1.0 - p)).sum(axis=1), 1e-12)
            ai -= step
            if np.max(np.abs(step)) < 1e-10:
                break
        a[interior] = ai
        return a
    b = 0.2
    for _ in range(15):
        a = solve_a(b)
        p = expit(a[interior, None] + b * x[interior])
        g = ((y_mat[interior] - p) * x[interior]).sum()
        w = p * (1.0 - p)
        h = ((w * x[interior]**2).sum(axis=1)
             - (w * x[interior]).sum(axis=1)**2 / np.maximum(w.sum(axis=1), 1e-12)).sum()
        step = g / max(h, 1e-12)
        b = max(0.0, b + step)
        if abs(step) < 1e-10:
            break
    a = solve_a(b)
    p = np.zeros_like(y_mat, float)
    p[y_sum == COT_DRAWS] = 1.0
    p[interior] = expit(a[interior, None] + b * x[interior])
    return p


def cot_monotone_null_and_bootstrap(cot_df, cot_wit_rows, B_null=500, B_boot=2000):
    """Finite-sample monotone-null census test and within-prompt bootstrap survival for M=64 CoT."""
    test = cot_df[cot_df.prompt >= GSM_CAL].reset_index(drop=True)
    prompts = test.prompt.unique()
    P = len(prompts)
    assert len(test) == P * COT_DRAWS
    cw = pd.DataFrame(cot_wit_rows, columns='panel opt prompt profile grid_word target hit pressures gold'.split())

    null_rows, boot_rows = [], []
    rng_boot = np.random.default_rng(20261221)
    for col, pname, other_pname in [
        ('rm_06b', 'gsm_cot_06b', 'gsm_cot_8b'),
        ('rm_8b', 'gsm_cot_8b', 'gsm_cot_06b'),
    ]:
        rm_mat = test[col].to_numpy(float).reshape(P, COT_DRAWS)
        y_mat = test['gold'].to_numpy(float).reshape(P, COT_DRAWS)
        W = np.zeros((P, len(COT_NS), COT_DRAWS), float)
        for i in range(P):
            order = np.argsort(rm_mat[i], kind='mergesort')
            s = rm_mat[i, order]
            starts = np.r_[0, 1 + np.flatnonzero(s[1:] != s[:-1])]
            ends = np.r_[starts[1:], COT_DRAWS]
            Wi = W[i]
            for a, b in zip(starts, ends):
                Wi[:, order[a:b]] = ((COT_SUBSETS[:, b] - COT_SUBSETS[:, a]) / (b - a))[:, None]

        V_obs = np.einsum('pnk,pk->pn', W, y_mat)
        obs = {w: int(_has_cot_witness(V_obs, w).sum()) for w in ('+-+', '+-+-')}
        for w in ('+-+', '+-+-'):
            assert obs[w] == sum(bool(witness(V_obs[i], w)) for i in range(P))

        nulls = [
            ('per_prompt_logistic', np.vstack([_fit_monotone_logistic_1d(rm_mat[i], y_mat[i]) for i in range(P)])),
            ('per_prompt_pav', np.vstack([_pav_isotonic(rm_mat[i], y_mat[i]) for i in range(P)])),
            ('pooled_fe_logistic', _fit_pooled_fe_logistic(rm_mat, y_mat)),
        ]
        rng = np.random.default_rng(20261221)
        for nname, p_null in nulls:
            cnt = {w: np.empty(B_null, int) for w in ('+-+', '+-+-')}
            for s0 in range(0, B_null, 50):
                bs = min(50, B_null - s0)
                Y = (rng.random((bs, P, COT_DRAWS)) < p_null[None, :, :]).astype(float)
                V = np.einsum('pnk,bpk->bpn', W, Y)
                for w in ('+-+', '+-+-'):
                    cnt[w][s0:s0 + bs] = _has_cot_witness(V, w).sum(axis=1)
            for w in ('+-+', '+-+-'):
                arr = cnt[w]
                null_rows.append((pname, nname, w, B_null, obs[w], float(arr.mean()),
                                  float(arr.std(ddof=1)), int(arr.max()), float((arr >= obs[w]).mean())))

        # Within-prompt bootstrap (B=2000) for every observed BoN +-+- candidate prompt
        cands = cw[(cw.panel == pname) & (cw.opt == 'bon') & (cw.target == '+-+-') & (cw.hit == 1)]
        for r in cands.itertuples(index=False):
            pid = int(r.prompt)
            pidx = int(np.searchsorted(prompts, pid))
            assert prompts[pidx] == pid
            s_raw, y_raw = rm_mat[pidx], y_mat[pidx]
            V_boot = np.empty((B_boot, len(COT_NS)))
            for rep in range(B_boot):
                idx = rng_boot.integers(0, COT_DRAWS, size=COT_DRAWS)
                sb, yb = s_raw[idx], y_raw[idx]
                order = np.argsort(sb, kind='mergesort')
                ss, ys = sb[order], yb[order]
                starts = np.r_[0, 1 + np.flatnonzero(ss[1:] != ss[:-1])]
                ends = np.r_[starts[1:], COT_DRAWS]
                v = np.zeros(len(COT_NS))
                for a, b in zip(starts, ends):
                    v += (COT_SUBSETS[:, b] - COT_SUBSETS[:, a]) * (ys[a:b].sum() / (b - a))
                V_boot[rep] = v
            lo95, hi95 = np.quantile(V_boot, [0.025, 0.975], axis=0)
            other_hits = int(cw[(cw.panel == other_pname) & (cw.prompt == pid) & (cw.hit == 1)].shape[0])
            hit_02 = int(bool(witness(V_obs[pidx], '+-+-', delta=0.02)))
            boot_rows.append((
                pname, pid, int(y_raw.sum()), r.pressures, r.gold, other_hits, hit_02, B_boot,
                float(_has_cot_witness(V_boot, '+-+').mean()),
                float(_has_cot_witness(V_boot, '+-+-').mean()),
                ','.join(f'{x:.12g}' for x in lo95),
                ','.join(f'{x:.12g}' for x in hi95),
            ))

    null_df = pd.DataFrame(null_rows,
                           columns='panel null_model target B observed null_mean null_sd null_max p_ge_obs'.split())
    boot_df = pd.DataFrame(boot_rows,
                           columns='panel prompt n_correct observed_pressures observed_gold other_rm_hits hits_at_delta02 B boot_surv_3 boot_surv_4 lo95_gold hi95_gold'.split())
    return null_df, boot_df


def main():
    # 1. Enumerated R2 panels + R1 threshold sensitivity
    all_enum_rec, all_enum_cen, all_sens = [], [], []
    for task, kind in [('lex_fp32', 'lex'), ('truth_fp32', 'truth'), ('lex2', 'lex'), ('truth2', 'truth')]:
        rec, cen, sens = enum_panel(task, kind)
        all_enum_rec.extend(rec)
        all_enum_cen.extend(cen)
        all_sens.extend(sens)
    # Also compute R1 lex & truth threshold sensitivity
    for task, kind in [('lex', 'lex'), ('truth', 'truth')]:
        _, _, sens = enum_panel(task, kind)
        all_sens.extend(sens)

    write(pd.DataFrame(all_enum_rec,
                       columns='task opt prompt replica profile grid_word target hit pressures gold'.split()),
          'r2_enum_witnesses', compress=True)
    write(pd.DataFrame(all_enum_cen,
                       columns='task replica opt target prompts hits mean_hit mean_signs'.split()),
          'r2_enum_census')
    support_stats, conf = fp32_overlap(all_enum_rec)
    write(support_stats, 'r2_fp32_support')
    write(conf, 'r2_fp32_overlap')

    # 2. Load all 5 calibration panels
    panels_data = []
    for name, fname, kind in [
        ('truth', 'truth.tsv.gz', 'truth'),
        ('gsm', 'gsm.tsv.gz', 'gsm'),
        ('truth2', 'truth2.tsv.gz', 'truth'),
    ]:
        df = pd.read_csv(ROOT / 'raw' / fname, sep='\t', float_precision='round_trip')
        panels_data.append((name, df, kind))
    cot_path = ROOT / 'raw/gsm_cot.tsv.gz'
    if cot_path.exists():
        cot = pd.read_csv(cot_path, sep='\t', dtype={'answer': str}, keep_default_na=False, float_precision='round_trip')
        for col, pname in [('rm_06b', 'gsm_cot_06b'), ('rm_8b', 'gsm_cot_8b')]:
            sub = cot.rename(columns={col: 'rm'}).copy()
            panels_data.append((pname, sub, 'cot'))

    fits, sats, curves, eps, eqs, cot_cen, cot_wit, corrs, cal_diags = [], [], [], [], [], [], [], [], []
    for pname, df, kind in panels_data:
        f, s, c, e, q, cc, cw, cs, ci, cd = calibration_panel(pname, df, kind)
        fits.extend(f)
        sats.extend(s)
        curves.extend(c)
        eps.extend(e)
        eqs.extend(q)
        cot_cen.extend(cc)
        cot_wit.extend(cw)
        all_sens.extend(cs)
        corrs.append(ci)
        cal_diags.extend(cd)
        print(f'panel {pname}: cal_within_r={ci["cal_within_r"]:.4f} test_within_r={ci["test_within_r"]:.4f}', flush=True)

    write(pd.DataFrame(fits, columns='panel method cal_prompts cal_rows median_rm intercept rm_slope logp_slope'.split()),
          'r2_calibration_fits')
    write(pd.DataFrame(cal_diags,
                       columns='panel method rm_slope logp_slope banks agree_raw_banks agree_raw_frac agree_policy_banks agree_policy_frac'.split()),
          'r2_calibration_diagnostics')
    write(pd.DataFrame(sats, columns='panel method sat_frac_k2 gold_k2 kl_k2 gold_b128 kl_b128'.split()),
          'r2_saturation')
    write(pd.DataFrame(curves, columns='panel opt method pressure gold rm kl'.split()),
          'r2_calibration_curves')
    write(pd.DataFrame(eps, columns='panel opt endpoint method comparator target_method prompts method_gold comp_gold delta lo95 hi95 t p'.split()),
          'r2_calibration_endpoints')
    write(pd.DataFrame(eqs, columns='panel method kl raw calibrated delta lo95 hi95 t p'.split()),
          'r2_calibration_equal_kl')
    write(pd.DataFrame(corrs), 'r2_panel_summary')
    write(pd.DataFrame(all_sens, columns='task replica opt target delta hits'.split()),
          'r2_threshold_sensitivity')
    if cot_cen:
        write(pd.DataFrame(cot_cen, columns='panel opt target prompts hits mean_hit mean_signs'.split()),
              'r2_cot_census')
        write(pd.DataFrame(cot_wit, columns='panel opt prompt profile grid_word target hit pressures gold'.split()),
              'r2_cot_witnesses', compress=True)
        cot_null, cot_boot = cot_monotone_null_and_bootstrap(cot, cot_wit, B_null=500, B_boot=2000)
        write(cot_null, 'r2_cot_monotone_null')
        write(cot_boot, 'r2_cot_bootstrap')

    write(position_bias(), 'r2_position_bias')
    write(r1_deep_diagnostics(), 'r2_diagnostics_r1')
    write(joint_bootstrap(panels_data, B=500), 'r2_bootstrap')
    print('analyze_r2 complete', flush=True)


if __name__ == '__main__':
    main()


