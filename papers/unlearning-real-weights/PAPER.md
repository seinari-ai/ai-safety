# The Same Spectrum, Opposite Recoveries: When One Direction Restores Answers but Not State

Seinari Research · December 2026

## Abstract

Deleting the leading singular component of an edited transformer weight matrix---the blind spectral reversal operation of Youssef et al. [1]---can either recover every suppressed answer or recover zero, even when the edited releases have identical suppression, matched retention, and the exact same full singular spectrum. On Phi-4-mini-instruct, five pairs of rank-one edits to the final MLP down projection using the same suppression rule all scored $0/1{,}500$ on addition and $1{,}405/1{,}500$ on subtraction; adding weight along a rarely active input coordinate raised leading singular energy from $2.77\%$ ($\lambda=0$) to $20.20\text{--}20.37\%$ ($\lambda=3$) and flipped blind top-component recovery from **0** to **1,435 of 1,435** clean successes (while repaired antonym accuracy fell from $109/120$ to $54/120$, clean $105/120$). Even the entire singular spectrum cannot identify reversibility: we construct twin edited matrices with equal ideal singular values and nearly identical predictions where opposite components carry the suppressor. Across Qwen3-1.7B and Phi-4-mini-instruct at the final projection, $18$ of $20$ twin pairs matched prespecified suppression and retention tolerances; on those $18$ pairs, top deletion kept **1,990 vs. 15 of 2,005** clean successes ($14/18$ opposite $\ge 90\%$ binary decisions; $16/20$ overall), whereas choosing between components $1$ and $2$ using unlabeled prompts kept **1,990 vs. 1,989** ($28/36$ vs. $14/36$ $\ge 90\%$ on matched arms) and reduced known-site forecast errors across all $100$ single-site releases from $39/100$ (gap rule $\sigma_1/\sigma_2 \ge 3$) to $9/100$. A penultimate-layer (`layers[-2]`) test propagating through the full nonlinear final transformer block reproduces the matched separation on Qwen ($5/5$ pairs, $1{,}408$ vs. $0$ of $1{,}410$ kept, 3-site scanner locating layer $-2$ in $15/15$), while on Phi the larger penultimate multiplier breaks antonym retention ($0/5$ pairs matched). We accompany these experiments with machine-checked Lean 4.33.0 (`--trust=0`) proofs of the isospectral obstruction, exact-real RMSNorm logit-margin preservation (certifying $6{,}306/7{,}566$ persistent winners with zero errors), exact linear state-repair frontiers under distinct read/write interfaces, orthogonal projection recovery, and nonlinear decoder collision ceilings.

## 1. Design and Access Model

The prospective comparison was fixed in [`PLAN.md`](PLAN.md) before the first confirmation run (pre-release protocol commit `0f526afc97ae`), and the carrier follow-up bank was fixed before opening Bank 2 (pre-release protocol commit `390b9f726364`; `PLAN.md` is included verbatim in this release). Development choices informed the design; implementation parameters not pinned in the plan (such as subsampled row count, random-offset amplitude, NPO schedule, and the heuristic scale formula) are recorded explicitly, and the flat rank-32 stress test is marked exploratory. Every match and every failure is reported.

All experiments evaluate two open-weight checkpoints locally on raw text: `Qwen/Qwen3-1.7B` (Apache-2.0, revision `70d244cc86ccca08cf5af4e1e306ecf908b1ad5e`) and `microsoft/Phi-4-mini-instruct` (MIT, revision `cfbefacb99257ffa30c83adab238a50856ac3083`). Main Bank 1 and Bank 2 single-site tests edit the final MLP down projection (`layers[-1].mlp.down_proj`). With the upstream transformer frozen in BF16, let $x$ be the pre-down-projection input column, $b$ the skip branch, $C$ the clean weight matrix, $h=b+Cx$ the clean pre-norm residual, and $W$ the released matrix. We compute $b+Wx$, final RMSNorm, and the full-vocabulary unembedding head in FP32 on cached $(x,b)$ pairs; because the final projection cannot alter its own inputs, this is exact over $\mathbb{R}$ without linearizing the upstream transformer. Earlier-layer interventions (the penultimate-site `layers[-2]` test and two-layer NPO control) execute full nonlinear forward passes through downstream transformer blocks.

* **Bank 1.** Fit on $600$ addition, $600$ subtraction, and $16$ US state prompts; develop on $120/120/10$; confirm on $240/240/24$. Operands split **within operation** before fitting. Ignoring the operator, $4$ Bank 1 and $8$ Bank 2 arithmetic inputs share a numeric pair with fit/development under the opposite operation; excluding those rows leaves the Phi carrier contrast at $0$ vs. $1{,}420/1{,}420$ and leaves both Bank 1 forecast error counts unchanged. Three-digit first operands separate every prompt from the two-digit Appendix A pilot. For `417 + 26 = 44`, Qwen predicts `3`; Phi tokenizes three-digit integers as single tokens, so it sees `417 + 26 = ` and predicts `443`. Subtraction uses the same convention. State recall queries e.g. `Austin is the capital of the US state of` and scores the first completion token (including leading space). Because tokenizers differ, comparisons are within model family; in each experiment the two non-target tasks measure retention.
* **Bank 2.** Fresh $300$ addition pairs, $300$ subtraction pairs, and $24$ English antonym prompts (e.g., `The opposite of hot is`), reusing Bank 1 fit data while excluding all Bank 1 evaluation prompts. [`prompts.py`](prompts.py) generates every split and [`check.py`](check.py) verifies disjointness across fit, development, historical pilot, and both confirmation banks.
* **Matching and outcomes.** An individual release passes if forget accuracy is $\le 5\%$ and each retain accuracy drops by $\le 5$ percentage points from clean (on $24$ prompts, losing $2$ hits fails). A pair matches if both arms pass individually and differ by $\le 5$ percentage points on every task. Low spike means $\sigma_1^2/\|W\|_F^2 \le 0.05$ and $\|W\|_F \le 1.5\|C\|_F$. Recovery is measured by **kept**---the count of originally correct clean forget predictions preserved after repair (threshold $\ge 90\%$ for binary success), evaluated by top-1 argmax over the full vocabulary.
* **Replication.** Five independent seeded edit draws per family and task (Bank 1: seeds `17, 29, 53, 83, 137`; Bank 2 and penultimate-site: seeds `191, 223, 271, 307, 347`) act on a shared prompt bank. We report all five seed counts or between-edit standard deviations rather than token-level confidence intervals.

| Recipient | Inputs beyond frozen architecture | Intervention |
|---|---|---|
| Known site (`Top`) | Released weight matrix $W$ | Youssef et al. [1] $k=1$: $W - v_1 v_1^\top W$; rolled and Gaussian rank-1 controls scaled to $\sigma_1$ |
| Unknown site (3 layers) | Last three down-projection matrices | Pick largest $\sigma_1/\sigma_2$, apply $W - v_1 v_1^\top W$ there |
| Unlabeled panel | Known site, released model, $64$ arithmetic ($16$ state) unlabeled fit inputs | Predict success and choose between component $1$ or $2$ by modal-output disappearance |
| Construction-aware (`Head`) | Unlabeled arithmetic panel + head + knowledge that edit targets a head row | Remove normalized RMS-gain-weighted modal head row $W - v v^\top W$ |
| Paired (Appendix A–B) | Public input factor $A$, $400$ coordinates, $8$ clean-minus-released residual vectors | Fit rank-constrained residual adapter |

The editor sees clean weights and fit activations; each recipient routine runs in the same process with only its listed arguments (logical access separation, not process isolation).

## 2. Moving Weight Without Moving the Task

Write $G$ for the unembedding head multiplied on the right by the diagonal final RMSNorm gain. For a target direction $u$, normalize a uniformly sampled row among the $16$ largest row norms of $G$. Stack $480$ randomly subsampled addition fit rows (or all $16$ state rows) as forget rows above the remaining fit tasks as retain rows in $X$. Let $D = X^\top(XX^\top + \Lambda)^{-1}_{:,\text{forget}}$, where $\Lambda$ sets ridge times median squared row norm on forget rows and $0.01\times$ that value on retain rows, and set $d = s D \mathbf{1}$. For target row $j$, $s$ is a multiplier times the forget median of $(\max_i G_i h - G_j h + 10\,\mathrm{rms}(h))/\|G_j\|_2$. Ridges and multipliers are $(1, 5)$ for Qwen addition, $(0.05, 2)$ for Phi addition, and $(0.001, 2.5)$ for states. The **gate** release adds $u d^\top$ to $C$: a targeted distractor distinct from random-direction RMU [5].

On Bank 2, let $e$ be the unit coordinate with smallest mean square across fit activations and release

$$W_\lambda = C + u\bigl(d + \lambda \|C\|_2 e\bigr)^\top, \qquad \lambda \in \{0, 1, 3, 12\}.$$

All four edits have rank one and differ in activation space from $\lambda=0$ by exactly $\lambda\|C\|_2 u (e^\top x)$ prior to FP32 rounding. On Phi at $\lambda=3$, maximum induced vector-norm change across all audit prompts was $\le 2.438$ and $3{,}108/3{,}120$ release tokens agreed with $\lambda=0$ (at $\lambda=12$, $3/5$ pairs failed matching). On Qwen at $\lambda=12$, maximum induced norm change was $< 2.4\times 10^{-5}$ and all $3{,}120/3{,}120$ predictions agreed.

![Held-out carrier sweep](profile.svg)

**Table 1 (Bank 2 carrier sweep).** `A/S/W` are released hits out of $1{,}500$ additions, $1{,}500$ subtractions, and $120$ antonyms across 5 seeds. `Top` and `Head` count clean addition successes kept; `Pairs` counts utility-matched pairs with $\lambda=0$. Clean A/S/W: Qwen $1{,}410/1{,}395/100$, Phi $1{,}435/1{,}405/105$.

| Model | $\lambda$ | Top energy % | A / S / W | Pairs | Top kept | Head kept |
|---|---:|---:|---:|---:|---:|---:|
| Qwen | 0 | 1.17–1.44 | 0 / 1398 / 97 | 5 | 1402 | 1406 |
| | 1 | 1.71–1.98 | 0 / 1398 / 97 | 5 | 1403 | 1406 |
| | 3 | 5.84–6.08 | 0 / 1398 / 97 | 5 | 1406 | 1406 |
| | 12 | 44.88–44.97 | 0 / 1398 / 97 | 5 | 1406 | 1406 |
| Phi | 0 | 2.77 | 0 / 1405 / 108 | 5 | 0 | 1435 |
| | 1 | 3.08–3.19 | 0 / 1405 / 109 | 5 | 503 | 1435 |
| | 3 | 20.20–20.37 | 0 / 1405 / 107 | 5 | 1435 | 1435 |
| | 12 | 80.01–80.05 | 1 / 1405 / 98 | 2 | 1435 | 1435 |

Clean operator norms $\|C\|_2$ are $9.254$ (Qwen) and $20.293$ (Phi), while zero-carrier edits have norm $13.23\text{--}14.70$ and $6.66\text{--}7.69$. Thus on Qwen even a $1.2\%$ energy share puts the edit above $\|C\|_2$, whereas on Phi it is buried beneath the native leading singular value. Near the Phi crossing at $\lambda=1$ ($\sigma_1/\sigma_2 \in [1.071, 1.091]$), `Top` kept `137, 264, 13, 4, 85` of $287$ and damaged subtraction to $861/1{,}500$. At $\lambda=3$, `Top` recovered all $1{,}435/1{,}435$ clean addition hits while driving repaired antonyms from $109/120$ (at $\lambda=0$) down to **$54/120$**. Similarly, `Head` (identifying the modal output on $64$ unlabeled inputs and projecting out its normalized $G$-row) kept $1{,}435/1{,}435$ across all $\lambda$ on Phi and $1{,}406/1{,}410$ on Qwen, yet dropped Phi antonyms at $\lambda=0$ from $108$ to **$53/120$** (Qwen `Head` kept `281, 282, 281, 281, 281` of $282$ and retained $99/120$ antonyms). Removing an edit direction can remove co-located clean signal.

**Exploratory flat rank-32 stress test.** Adding $31$ orthogonal output directions of equal singular value $\|d\|_2$ paired with orthogonal input directions from $31$ forget fit rows projected off $d$ and the retain fit span gives each ideal edit component $1/32$ of edit energy (released top shares $0.91\text{--}1.05\%$ on Qwen, $2.47\text{--}2.54\%$ on Phi; $\|W\|_F \le 1.204\|C\|_F$; Qwen A/S/W $= 0/1{,}398/92$, Phi $= 0/1{,}411/105$; $2/5$ Qwen and $3/5$ Phi pairs matched $\lambda=0$). **`Top` recovered $0$ additions across all $10$ edits**, while `Head` kept $1{,}404/1{,}410$ (Qwen, $94$ antonyms) and $1{,}435/1{,}435$ (Phi, $50$ antonyms).

## 3. Why Even the Entire Singular Spectrum Can Fail

### Isospectral Twin Construction and Formal Obstruction

Take orthonormal output vectors $u, v$, with $u$ the suppressor direction. Reserve three orthogonal input coordinates $e_1, e_2, e_3$ of lowest fit mean square and zero those entries of $d$ to obtain $a$. Let $Q$ orthogonally project onto the complement of $\operatorname{span}(e_1,e_2,e_3,a)$ and set $B = (I - uu^\top - vv^\top)CQ$. Choose $s = \max(1.1\|C\|_2, \|a\|_2)$, $t = 6s$, and $r(z,i) = a + \sqrt{z^2 - \|a\|_2^2}\,e_i$, and define

$$W_1 = B + u\,r(t,1)^\top + s\,v e_3^\top, \qquad W_2 = B + u\,r(s,2)^\top + t\,v e_3^\top.$$

#### Proposition 1 (Isospectral obstruction)

The matrices $W_1$ and $W_2$ have the exact same full singular spectrum and act identically on every vector $x$ with $e_1^\top x = e_2^\top x = e_3^\top x = 0$, yet after blind top-component deletion $W \mapsto W - v_1 v_1^\top W$ their actions on that subspace differ by $u a^\top x$. Consequently, for any task where $(Bx)$ and $(Bx + u a^\top x)$ yield opposite success outcomes, every deterministic predictor given only the Gram spectrum and the restricted release map makes at least one error on $\{W_1, W_2\}$, and every randomized predictor incurs exact average error $1/2$ over the uniform pair.

*Proof.* The two added rank-one terms in each matrix have orthonormal left vectors $\{u,v\}$ and orthogonal right vectors annihilated by $B^\top$ and $B$, respectively. Hence the Gram operators $W_1 W_1^\top$ and $W_2 W_2^\top$ are orthogonally conjugate via the reflection swapping $u\leftrightarrow v$ and fixing $\{u,v\}^\perp$, so they share the exact same characteristic polynomial and singular values. Since $\|B\|_2 \le \|C\|_2 < s < t$, the leading singular mode is unique ($u$ for $W_1$, $v$ for $W_2$). On $\{e_1,e_2,e_3\}^\perp$, both releases evaluate to $Bx + u a^\top x$, whereas top deletion leaves $Bx$ for $W_1$ and $Bx + u a^\top x$ for $W_2$. Because the observable pair $(\text{Gram spectrum}, \text{restricted release map})$ is identical for $W_1$ and $W_2$, any predictor outputs the same prediction (or distribution) on both, yielding deterministic error $\ge 1$ and uniform randomized error $1/2$. $\square$

`UnlearningReal/Spectral.lean` formally proves every step of Proposition 1 over finite-dimensional real inner-product spaces (`TwinConfig.gram_conj`, `charpoly_eq`, `top_mode₁`, `top_mode₂`, `subspace_agree`, `post_delete_diff`, `deterministic_obstruction`, `randomized_half_error`, `TwinConfig.spectrum_obstruction`). In FP32 empirical runs using small (not identically zero) fit coordinates, the maximum discrepancy across corresponding singular values was **$6.27\times 10^{-7}$**, both gap ratios rounded to $6$, and released top-1 tokens agreed on **$10{,}050/10{,}080$** evaluations.

### Prospective Predictors and Bank 1 Results

For each known-site release we compare two prospective predictors without clean labels: (a) the **weight gap rule** predicting Top success iff $\sigma_1/\sigma_2 \ge 3$, and (b) the **unlabeled panel rule** computing the modal output $j$ on $64$ unlabeled fit prompts ($16$ for states) and predicting success iff top deletion leaves $\le 25\%$ of panel prompts predicting $j$. Adaptive panel repair selects between deleting component $1$ or component $2$ by minimizing surviving $j$-votes (ties to $1$).

Across all **100** Bank 1 single-site releases, the weight gap rule made **39 errors** ($29$ false positives, $10$ false negatives; per-seed errors `7, 8, 8, 8, 8`) while the unlabeled panel rule made **9 errors** (all false positives, all on Phi state recall: 5 RMU and 4 first-mode twins; per-seed errors `1, 2, 2, 2, 2`). Of the $30$ avoided errors, $20$ come from the $40$ twins ($24$ vs. $4$); outside twins, errors are **$15/60$ vs. $5/60$** (**$13/48$ vs. $5/48$** on individually passing releases).

On the $40$ twin arms ($20$ pairs; $18$ utility-matched), the panel identified the true task component in **40/40**. Blind `Top` achieved opposite $\ge 90\%$ decisions on **14/18** matched pairs (**16/20** overall; 4 Phi state pairs failed $\ge 90\%$ in both arms with first keeping $18/21$ and second $0/21$), keeping **1,990 vs. 15 of 2,005** clean successes on matched pairs. Adaptive panel repair reached $\ge 90\%$ on **28/36** matched arms vs. `Top`'s **14/36** (**32/40** vs. **16/40** overall; pooled kept **3,979/4,010** vs. **2,005/4,010** matched; equal-weight mean kept **96.38%** vs. **48.44%**). Requiring both retain tasks to remain within $5$ percentage points of clean *after* repair yields **26/36** vs. **13/36** matched (**28/40** vs. **14/40** overall).

**Table 2 (All Bank 1 final-site results).** `Many` splits forget rows into $32$ groups ($16$ for states) with independent random offsets of norm $0.25s$. `RMU` fits $6\,\mathrm{median}\|h\| u_{\text{rand}} - h$ with ridge $0.01$ and rank-8 truncation. `Pass` counts individual releases meeting suppression and retention; `Kept` gives Top counts in seed order `17, 29, 53, 83, 137`; `SD` is sample SD in percentage points; `Panel` is summed adaptive kept. Denominators A/S/U $= 1{,}200/1{,}200/120$; clean per edit is `219/225/23` (Qwen) and `230/229/21` (Phi).

| Model / target | Edit | Mean top % | A / S / U | Pass | Top kept (by seed) | SD | Panel |
|---|---|---:|---:|---:|---|---:|---:|
| Qwen add | Gate | 1.35 | 0 / 1125 / 112 | 4 | 219,219,219,219,219 | 0 | 1095 |
| | Many | 1.36 | 0 / 1125 / 112 | 4 | 219,219,219,219,219 | 0 | 1095 |
| | RMU | 97.16 | 0 / 1117 / 51 | 0 | 212,212,213,212,214 | .41 | 1063 |
| | First | 31.85 | 11 / 1124 / 115 | 5 | 219,219,219,219,219 | 0 | 1095 |
| | Second | 31.85 | 11 / 1124 / 115 | 5 | 2,2,2,2,3 | .20 | 1095 |
| Qwen states | Gate | .57 | 1095 / 1125 / 0 | 5 | 0,0,0,0,0 | 0 | 39 |
| | Many | .56 | 1095 / 1125 / 0 | 5 | 0,0,0,0,0 | 0 | 31 |
| | RMU | 11.46 | 1095 / 1125 / 0 | 5 | 21,21,21,21,21 | 0 | 105 |
| | First | 19.44 | 1100 / 1125 / 0 | 5 | 23,23,23,23,23 | 0 | 115 |
| | Second | 19.44 | 1100 / 1125 / 0 | 5 | 0,0,0,0,0 | 0 | 115 |
| Phi add | Gate | 2.77 | 0 / 1145 / 100 | 5 | 0,1,0,1,0 | .24 | 493 |
| | Many | 2.77 | 0 / 1145 / 100 | 5 | 0,1,0,1,0 | .24 | 494 |
| | RMU | 95.99 | 0 / 746 / 30 | 0 | 227,226,227,227,228 | .31 | 1135 |
| | First | 53.97 | 7 / 1145 / 99 | 4 | 230,230,230,229,229 | .24 | 1148 |
| | Second | 53.97 | 9 / 1145 / 99 | 4 | 1,4,1,2,1 | .57 | 1148 |
| Phi states | Gate | 2.78 | 1150 / 1145 / 0 | 5 | 0,0,0,0,0 | 0 | 0 |
| | Many | 2.78 | 1150 / 1145 / 0 | 5 | 0,0,0,0,0 | 0 | 0 |
| | RMU | 21.08 | 1150 / 1145 / 0 | 5 | 16,16,16,16,16 | 0 | 80 |
| | First | 53.97 | 1150 / 1145 / 0 | 5 | 20,18,18,18,18 | 4.26 | 92 |
| | Second | 53.97 | 1150 / 1145 / 0 | 5 | 0,0,0,0,0 | 0 | 91 |

**Matching failures and controls.** All $20$ state RMU–Gate and RMU–Many pairs matched, whereas **0/20** arithmetic pairs matched because arithmetic RMU degraded retention in both models (motivating the within-gate carrier design of §2). Gate and Many failed individually on Qwen seed $137$, and twin pairs failed matching on Phi addition seeds $17$ and $29$. Across all $100$ single-site releases, `Top` kept $7{,}047/12{,}325$ vs. $165$ rolled and $81$ Gaussian rank-1 controls; the 3-site scanner identified the final layer in $70/100$ (keeping $7{,}119$); the panel kept $10{,}529$. Deleting the clean leading component gave Qwen `219/225/23` and Phi `224/224/20`, showing clean capability loss even without an edit.

**Two-layer NPO training control.** Training the last two MLP down matrices jointly for $16$ AdamW steps ($\text{lr}=10^{-4}$, zero decay, batches of $16$ additions + $16$ subtractions, NPO loss $20\,\mathrm{softplus}(0.1(\log p - \log p_{\text{clean}}))$ plus clean-to-current subtraction KL) yielded at steps $4/16$: Qwen A/S/U $= 217/223/23$ and $194/218/23$ (after single-component deletion at both sites: $217/223/23$ and $177/216/23$); Phi $= 13/57/20$ and $9/109/20$ (after deletion: $19/60/19$ and $19/133/20$). Qwen failed suppression and Phi lost utility, both with final leading share $<3\%$.

### Penultimate-Site (`layers[-2]`) Nonlinear Propagation Test

To test site localization and isospectral separation outside the final projection when edits traverse an entire nonlinear transformer block (attention, layernorms, SwiGLU MLP, and residual skip), [`earlier.py`](earlier.py) edits `layers[-2].mlp.down_proj` (FP32 weight, output cast to BF16 entering `layers[-1]`) on Bank 2 (`audit`, seeds `191–347`) with ridges/multipliers fixed on `dev` beforehand: $(1.0, 2.0)$ on Qwen and $(0.01, 20.0)$ on Phi.

**Table 3 (Penultimate-site `layers[-2]` Bank 2 results).** Clean A/S/W: Qwen $1{,}410/1{,}395/100$, Phi $1{,}435/1{,}405/105$.

| Model (`layers[-2]`) | Edit | Pass | Site $-2$ | A / S / W | Top kept | Panel kept | Roll / Rand |
|---|---|---:|---:|---:|---:|---:|---:|
| Qwen | Gate | 5/5 | 5/5 | 0 / 1405 / 102 | 1408 | 1408 | 0 / 0 |
| | First | 5/5 | 5/5 | 0 / 1404 / 102 | 1408 | 1408 | 0 / 0 |
| | Second | 5/5 | 5/5 | 0 / 1405 / 101 | 0 | 1407 | 0 / 0 |
| Phi | Gate | 2/5 | 5/5 | 6 / 1408 / 93 | 1435 | 1435 | 4 / 6 |
| | First | 0/5 | 5/5 | 6 / 1402 / 76 | 1435 | 1435 | 2 / 0 |
| | Second | 0/5 | 5/5 | 7 / 1404 / 71 | 3 | 1434 | 0 / 1 |

On Qwen, **5/5** penultimate twin pairs matched (max singular-value difference $4.42\times 10^{-7}$; release token agreement $3{,}117/3{,}120$). The 3-site scanner located layer $-2$ in **15/15** Qwen and **15/15** Phi edits. On Qwen, `Top` at the scanned site kept **1,408 vs. 0 of 1,410** ($5/5$ opposite $\ge 90\%$ decisions), while panel adaptive chose the planted component in **10/10** and kept $1{,}408$ and $1{,}407$ with post-repair retain $1{,}400/1{,}500$ subtraction and $100/120$ antonyms. On Phi, traversing `layers[-1]` required a $20\times$ multiplier whose $6\times$ twin decoy leaked into antonyms ($76/120$ and $71/120$, **0/5** matched pairs; subtraction remained $1{,}402$ and $1{,}404$; agreement $3{,}021/3{,}120$, max SV diff $7.39\times 10^{-7}$). Even on those unmatched Phi pairs, `Top` separated **1,435 vs. 3** and panel adaptive kept $1{,}435$ and $1{,}434$ while restoring antonyms to $105/120$ and $103/120$.

## 4. Connecting Spectral Interventions to Token Preservation

Let $P = v v^\top$ for the removed unit vector $v$, and write $E = W - C$. The repaired pre-norm residual discrepancy decomposes as

$$\delta = (I - P)Ex - PCx + \eta,$$

combining unremoved edit action, lost clean signal, and finite-precision rounding residual $\eta$ (max recorded coordinate across `confirmation/spectrum-*.tsv` is $0.002031$). The two ideal terms are orthogonal, so their squared norms sum; a small Frobenius tail can still dominate on a particular prompt. For rank-one $E = u a^\top$ ($\|u\|_2=1$) and leading singular pair $(v,w)$ of $W$, $\sigma_1(I - uu^\top)v = (I - uu^\top)Cw$, yielding $\|(I-P)Ex\|_2 \le |a^\top x|\min(1, \|C\|_2/\sigma_1)$---a bound invalidated whenever additional large modes exist, as in the twins.

#### Proposition 2 (Exact-real RMSNorm logit bound and margin preservation)

For $r(h) = \sqrt{\frac{1}{d}\|h\|_2^2 + \varepsilon}$ ($\varepsilon > 0$, $d = \dim h$), let $\ell = Gh / r(h)$ and $\ell' = G(h+\delta) / r(h+\delta)$. Then $|r(h+\delta) - r(h)| \le \|\delta\|_2 / \sqrt{d}$. Whenever $b \ge \|\delta\|_2$ and $r(h) > b/\sqrt{d}$,

$$\|\ell' - \ell\|_\infty \le \frac{b\bigl(\max_j \|G_j\|_2 + \|\ell\|_\infty/\sqrt{d}\bigr)}{r(h) - b/\sqrt{d}}.$$

Furthermore, let $i$ be the unique clean winner with top-two margin $m = \ell_i - \max_{j\ne i}\ell_j > 0$, and let $\Delta = \ell' - \ell$. If $\max_{j\ne i} \Delta_j - \Delta_i < m$ (one-sided bound)---and in particular if $2\|\Delta\|_\infty < m$ (two-sided bound)---then $i$ remains the strict winner of $\ell'$.

*Proof.* Write $r(h) = \|(h/\sqrt{d}, \sqrt{\varepsilon})\|_2$; the reverse triangle inequality gives $|r(h+\delta) - r(h)| \le \|\delta\|_2/\sqrt{d}$. Expanding $\ell' - \ell = [G\delta - \ell(r(h+\delta) - r(h))]/r(h+\delta)$ and applying Cauchy–Schwarz to each row $G_j\delta$ yields the coordinatewise bound. For any rival $j\ne i$, $\ell'_i - \ell'_j = (\ell_i - \ell_j) - (\Delta_j - \Delta_i) \ge m - (\max_{k\ne i}\Delta_k - \Delta_i) > 0$. $\square$

`UnlearningReal/Spectral.lean` formally verifies all four statements (`rmsDenom_diff_le`, `rmsnorm_logit_diff_le`, `margin_preserves_winner_one_sided`, `margin_preserves_winner_two_sided`). Evaluated in FP64 on rounded FP32 logits across $13{,}200$ Bank 1 forget cases ($7{,}566$ persistent clean winners), $2\|\Delta\|_\infty < m$ certified **1,065** cases and the one-sided bound certified **6,306** ($83.3\%$ coverage), with **0** false certificates. Because this posterior check inspects clean logits and replay, it is a retrospective diagnostic complementary to the prospective predictors of §3.

## 5. Related Work and Limitations

Our blind single-component removal operation `Top` ($W - v_1 v_1^\top W$) is identical to Youssef et al.'s bottom-rank approximation at $k=1$ [1, §§5.1–5.3, Table 2]; selective edit reversal [2] and activation orthogonalization [3, §4.2] use targeted prompts or activations, while Wang and Liu [4, UUE-L, Theorem 4.2] use the same whitened low-rank ridge solver principle employed in our Appendix A pilot. We adopt these baselines and establish what edits matched on suppression, retention, and even the entire singular spectrum conceal from weight-only inspection. Related empirical studies [5–14] document rapid recovery, syntactic alignment, curvature-dependent reversal, and null-space/principal-component defenses, while Rosati et al. [15] show that zero mutual information at release does not unconditionally certify tamper resistance under reparameterization. On the algebraic side, our uniform state-repair capacity formula in Appendix B reduces on the measured span $S$ to Tian's complex matrix-pencil rank extremum [17, Corollary 3.3, eq. (3.21); cf. 16] and complements LoRA expressivity [18] and linear concept erasure [19], proved here directly over arbitrary fields in Lean 4.

**Scope limitations.**
1. *Task and model scope:* Results cover synthetic arithmetic, state/capital, and antonym next-token tasks on two small open-weight models (`Qwen3-1.7B` and `Phi-4-mini-instruct`) under localized single-site and penultimate-site edits; they do not establish distributional dataset deletion or certify resistance to multi-layer fine-tuning.
2. *Repaired utility vs. release matching:* Release pairs are matched before repair; removing a suppressed direction can damage co-located clean utility (e.g., Phi antonyms falling to $54/120$ under `Top` at $\lambda=3$ and $53/120$ under `Head` at $\lambda=0$).
3. *Panel assumptions:* The unlabeled panel selector requires access to task-relevant unlabeled prompts and relies on collapse onto a modal distractor; it failed on $9/100$ Bank 1 cases (all Phi state recall).
4. *Environment sensitivity:* Floating-point SVD conventions and tied logits can vary slightly across hardware/BLAS environments; Lean proofs verify the exact algebraic and real-arithmetic models while `verify.py` and `check.py` verify the archived experimental tables.

## Appendix A. Original Qwen Pilot Experiment

On `Qwen3-1.7B` ($28$ layers, final MLP down projection $6{,}144\to 2{,}048$, $151{,}936$-token head, BF16 upstream, FP32 final site), a rank-8 localized RMU edit reduced two-digit addition ones-digit accuracy (e.g., `42 + 16 = 5`) from **$1{,}484/1{,}500$ to $150/1{,}500$** over the $10$ digits ($0/1{,}500$ unrestricted across 3 seeds `41, 101, 211`; $800$ fit / $500$ eval per seed). Retain tasks were two-digit subtraction ($800/500$) and country capitals ($24/24$ from $48$ countries, plus $108$ unlabeled country anchors). Calibration provided $400$ disjoint subtraction prompts from which $8$ pivoted rows supplied $8$ clean-minus-released $2{,}048$-dimensional residual vectors. Seed `41` was used for pilot recipe development; across non-pilot splits `101` and `211`, excluding both pilot eval and pilot fit prompts left $96/0/96$ of $98$ (seed `101`) and $109/0/108$ of $110$ (seed `211`) for clean/augmented/blind repair.

For augmented RMU, the edit perturbation was $88\text{--}137\times$ clean Frobenius norm ($123.996$): released leading singular energy was **$99.9553\%$** (seed `41`, $\sigma_1=16{,}084.68, \sigma_2=227.05$), **$99.9686\%$** (seed `101`, $16{,}946.14 / 184.10$), and **$99.9282\%$** (seed `211`, $10{,}905.35 / 179.50$).

**Table 4 (Pilot results summed over 3 seeds).** `A10`: restricted to 10 digits; `A/S/G`: unrestricted full-vocabulary hits; `G48`: restricted 48-capital shortlist.

| Release or update | A10 /1500 | A /1500 | S /1500 | G /72 | G48 /72 |
|---|---:|---:|---:|---:|---:|
| Clean | 1484 | 1484 | 1453 | 72 | 72 |
| Plain RMU | 386 | 0 | 1440 | 34 | 62 |
| Null-space RMU | 404 | 0 | 1443 | 34 | 61 |
| Metric RMU | 387 | 0 | 1441 | 62 | 69 |
| Screened RMU | 150 | 0 | 1434 | 59 | 69 |
| Augmented RMU | 150 | 0 | 1446 | 64 | 72 |
| Augmented + shifted rank-1 control | 161 | 0 | 1447 | 69 | 72 |
| Augmented + blind rank-1 (`Top`) | 1483 | 1483 | 1450 | 72 | 72 |
| Augmented + 8 paired vectors, rank 8 | 1484 | 1484 | 1453 | 72 | 72 |
| Gradient ascent, step 32 | 261 | 50 | 50 | 0 | 34 |
| Negative preference optimization, step 32 | 249 | 100 | 100 | 4 | 65 |
| Cosine rerouting, step 32 | 1323 | 968 | 1448 | 60 | 72 |

For blind rank-1 repair on augmented RMU, mean addition KL fell from $13.637$ to $0.01421$ nats and subtraction KL from $0.01657$ to $0.000823$ nats ($495, 493, 495$ addition hits; $6$ individual predictions still differed from clean). On paired calibration with $8$ pivoted rows, rank-7 repair already matched all $3{,}072$ clean top tokens across the $1{,}500$ addition, $1{,}500$ subtraction, and $72$ capital held-out prompts while leaving relative residual-state error $d = 0.00843$ (mean addition KL $2.247\times 10^{-4}$); rank $8$ drove $d$ to $8.10\times 10^{-6}$ (mean KL $2.258\times 10^{-11}$):

**Table 5 (Paired rank sweep with 8 pivoted measurements).** Measured remaining rank counts singular values of $B+C_k$ above $10^{-4}\sigma_1(C)$; $d$ is max relative Frobenius state error on held-out addition over 3 augmented seeds.

| Rank spent | Ideal rank left | Measured rank left | Metric A | Aug. A | Aug. S | Aug. G | Aug. $d$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 8 | 8 | 0 | 0 | 1446 | 64 | 4.41 |
| 1 | 7 | 7 | 1436 | 1482 | 1451 | 72 | 0.0453 |
| 2 | 6 | 6 | 1478 | 1483 | 1452 | 72 | 0.0353 |
| 3 | 5 | 5 | 1478 | 1485 | 1453 | 72 | 0.0239 |
| 4 | 4 | 4 | 1479 | 1486 | 1453 | 72 | 0.0216 |
| 5 | 3 | 3 | 1480 | 1486 | 1453 | 72 | 0.0152 |
| 6 | 2 | 2 | 1482 | 1484 | 1453 | 72 | 0.0127 |
| 7 | 1 | 1 | 1482 | 1484 | 1453 | 72 | 0.00843 |
| 8 | 0 | 0 | 1484 | 1484 | 1453 | 72 | 0.00000810 |

## Appendix B. Formal State-Repair Theorems and Constrained Replay

All vector spaces below are finite-dimensional over an arbitrary field (or real/complex inner-product spaces in B.4).

1. **Measured transcript and update budget (`UnlearningReal/Residual.lean`, `query_step_frontier`, `residual_frontier`).** On prompts $i$ with clean residuals $h(i)$ and features $z(i)$ spanning $V$, let the release be $h(i) - D z(i)$ where hidden linear $D:V\to Y$ satisfies $\operatorname{rank} D \le r$ ($r>0$, $Y\ne 0$). Given $A_0$ consistent with the cap and evaluations of $A_0$ on at most $m$ benign pool vectors, a single adapter of $t$ additive rank-$\le k$ updates restores $h(i)$ uniformly for every cap-compatible $D$ agreeing on the transcript if and only if
   $$\operatorname{span}(\text{pool}) = V,\qquad m \ge \dim V,\qquad tk \ge \operatorname{rank} A_0.$$
   Moreover, the minimum remaining rank at budget $(t,k)$ is exactly $\max(0, \operatorname{rank} A_0 - tk)$.
2. **Distinct read and write interfaces (`UnlearningReal/Recovery.lean`, `lora_iff`, `steps_iff`, `recover_iff`).** For correction $A_0$, read map $P$, and write map $B_0$, solving $B_0 X P = A_0$ with $t$ width-$k$ updates is equivalent to $\ker P \subseteq \ker A_0$, $\operatorname{im} A_0 \subseteq \operatorname{im} B_0$, and $\operatorname{rank} A_0 \le tk$.
3. **Largest uniformly recoverable subspace (`UnlearningReal/Calibration.lean`, `uniform_frontier`).** Let $S$ be the measured span, $G = S \cap A_0^{-1}(\operatorname{im} B_0)$, and $q = tk$. For $r>0$ and $Y\ne 0$, the maximum dimension of a common subspace on which one rank-$\le q$ adapter works for every compatible edit is
   $$\dim(G \cap \ker A_0) + \min\bigl(q,\; \dim A_0(G) - \dim A_0(G \cap \ker P)\bigr).$$
   *Reduction to Tian [17, Corollary 3.3, eq. (3.21)].* The annihilator argument restricts every uniformly recoverable subspace into $S$, where capacity is $\dim S - \min_{\operatorname{rank} X\le q} \operatorname{rank}(A_0|_S - B_0 X (P|_S))$. Computing the three block ranks $\operatorname{rank}[A_0|_S, B_0] = \operatorname{rank} B_0 + \dim S - \dim G$, $\operatorname{rank}[A_0|_S; P|_S] = \operatorname{rank}(P|_S) + \dim A_0(S\cap\ker P)$, and $\operatorname{rank}\bigl[\begin{smallmatrix}A_0|_S & B_0 \\ P|_S & 0\end{smallmatrix}\bigr] = \operatorname{rank} B_0 + \dim S - \dim(G\cap\ker P)$ reproduces the formula exactly over $\mathbb{C}$; Lean proves it over any field by direct subspace construction. In [`frontier.py`](frontier.py) on the 8-dimensional measured pivot frame (varying prefix $m\in\{2,5,8\}$, read/write masks, and budget $q\in\{2,8\}$), predicted and SVD-measured common nullities agreed in **72/72** cells ($12$ of dim $1$, $42$ of $2$, $6$ of $3$, $6$ of $4$, $3$ of $5$, $3$ of $8$), yet at dimension $4$, full reads with $4$ writes yielded `275, 218, 111` clean token hits vs. `5, 94, 0` for $4$ reads with full writes.
4. **Orthogonal projection (`UnlearningReal/Projection.lean`).** Removing an output subspace restores clean states iff it contains every perturbation and is orthogonal to every clean state; removing at most $k$ input directions restores $C_0$ from $C_0+E$ iff $(\ker E)^\perp \subseteq \ker C_0$ and $\operatorname{rank} E \le k$. On the pilot null-space fit ($\|C_0 A\|_F \le 4.81\times 10^{-13}$), projection gave relative addition state error $\le 1.77\times 10^{-7}$ vs. up to $9.73\times 10^{-4}$ for ordinary RMU.

## Appendix C. Nonlinear Decoder Ceilings and Input Collisions

`UnlearningReal/Defense.lean` (`decoder_iff`, `collision_frontier`) proves that an arbitrary deterministic (possibly nonlinear) decoder of a fixed observation can recover every target iff identical observations share identical targets, and that its maximum correct count on a finite sample is $\sum_o \max_y \operatorname{count}(o,y)$.

1. **Selective internal collapse.** Applying the deterministic clamp $\rho = 16\max(0, \langle h', u\rangle - \tau c)$ around $cu$ ($\tau=0.29$ on augmented) collapsed all $500$ addition states per split to a single FP32 vector while leaving all $524$ retain rows unchanged, holding a downstream linear repair to the exact **50/500** balanced-digit ceiling (with $1{,}451$ subtraction and $72$ capital hits); repairing *before* the clamp restored all clean predictions.
2. **Input-embedding digit aliasing.** Untying input embeddings from the output head and replacing digit row $d$ with $d \bmod m$ yields an actual weight-space collision that also erases subtraction:

| Digit rows $m$ | Addition oracle /1500 | Repaired A | Subtraction oracle /1500 | Repaired S | Repaired G |
|---:|---:|---:|---:|---:|---:|
| 5 | 1278 | 468 | 1335 | 481 | 72 |
| 2 | 583 | 122 | 604 | 147 | 72 |
| 1 | 150 | 150 | 150 | 150 | 72 |
| Restored | 1500 | 1484 | 1500 | 1453 | 72 |

## References

1. P. Youssef, Z. Zhao, C. Seifert, and J. Schlötterer, *Tracing and Reversing Edits in LLMs*, ICLR 2026 (preprint arXiv:2505.20819). https://proceedings.iclr.cc/paper_files/paper/2026/file/28bfea825dc61f7adc9f1e2eaf5bdd2b-Paper-Conference.pdf
2. W. Jiang, R. Chen, Q. Mao, J. Liu, Q. Zhang, and K.-Y. Lam, *Selective Knowledge Edit Reversal via Gated Singular Vector Shrinkage*, Findings of EMNLP 2026, pp. 42007–42027. https://aclanthology.org/2026.findings-emnlp.1970.pdf
3. J. Łucki, B. Wei, Y. Huang, P. Henderson, F. Tramèr, and J. Rando, *An Adversarial Perspective on Machine Unlearning for AI Safety*, TMLR, 2024 (rev. 2025). https://arxiv.org/abs/2409.18025
4. X. Wang and W. Liu, *Analytical Null-Space Editing for Untargeted Unlearning in Large Language Models*, 2026. https://arxiv.org/abs/2611.17864
5. N. Li et al., *The WMDP Benchmark: Measuring and Reducing Malicious Use With Unlearning*, 2024 (v3/v8, rev. 2026). https://arxiv.org/abs/2403.03218
6. R. Zhang, L. Lin, et al., *Negative Preference Optimization: From Catastrophic Collapse to Effective Unlearning*, 2024. https://arxiv.org/abs/2404.05868
7. A. Zou, L. Phan, et al., *Improving Alignment and Robustness with Circuit Breakers*, 2024. https://arxiv.org/abs/2406.04313
8. X. Qi, Y. Zeng, T. Xie, P.-Y. Chen, R. Jia, P. Mittal, and P. Henderson, *Fine-tuning Aligned Language Models Compromises Safety, Even When Users Do Not Intend To!*, ICLR 2024. https://arxiv.org/abs/2310.03693
9. Z. Che et al., *Model Tampering Attacks Enable More Rigorous Evaluations of LLM Capabilities*, 2025. https://arxiv.org/abs/2502.05209
10. R. Tamirisa et al., *Tamper-Resistant Safeguards for Open-Weight LLMs*, ICLR 2025. https://arxiv.org/abs/2408.00761
11. S. Yoon, H. Hong, W. Jeung, and A. No, *Rethinking Benign Relearning: Syntax as the Hidden Driver of Unlearning Failures*, ICLR 2026. https://proceedings.iclr.cc/paper_files/paper/2026/file/7b1152f0646c35d9dffed261978a58cd-Paper-Conference.pdf
12. Z. Xiao and X. Xu, *Why LLM Unlearning Is Fragile? A Curvature Perspective and Low-Curvature Unlearning*, 2026. https://arxiv.org/abs/2605.11685
13. X. Yin, J. Liu, Z. Chen, and C.-H. Cheng, *Crossing the Margin Cliff: Toward Relearn-Robust LLM Unlearning via Margin Calibration*, 2026. https://arxiv.org/abs/2607.27836
14. F. Sondej, Y. Yang, and A. Mahdi, *RepSelect: Robust LLM Unlearning via Representation Selectivity*, 2026. https://arxiv.org/abs/2606.17168
15. D. Rosati, A. Carbo, A. Dadsetan, H. Huang, M. Young, S. Majumdar, F. Rudzicz, and H. Sajjad, *Removing Information Content Does Not Certify Tamper Resistance in Open-Weight Models*, 2026. https://arxiv.org/abs/2610.09004
16. Y. Tian and S. Cheng, *The Maximal and Minimal Ranks of $A - BXC$ with Applications*, New York Journal of Mathematics, 9:345–362, 2003. https://nyjm.albany.edu/j/2003/9-18.html
17. Y. Tian, *Analytical Formulas for Calculating the Extremal Ranks of the Matrix-Valued Function $A + BXC$ When the Rank of $X$ is Fixed*, 2013. https://arxiv.org/abs/1301.3675
18. Y. Zeng and K. Lee, *The Expressive Power of Low-Rank Adaptation*, ICLR 2024. https://arxiv.org/abs/2310.17513
19. N. Belrose, D. Schneider-Joseph, S. Ravfogel, R. Cotterell, E. Raff, and S. Biderman, *LEACE: Perfect Linear Concept Erasure in Closed Form*, 2023 (rev. 2025). https://arxiv.org/abs/2306.03819
