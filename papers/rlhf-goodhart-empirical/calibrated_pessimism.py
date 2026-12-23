"""Fit once on disjoint prompts. Replace the proxy with reward() before selection or RL."""
import numpy as np
from scipy.optimize import minimize
from scipy.special import expit


def fit(rm, logp, correct):
    """Return [intercept, proxy slope, log-likelihood slope] in original units."""
    x = np.column_stack((rm, logp)).astype(float)
    y = np.asarray(correct, float)
    if not np.isfinite(x).all() or y.shape != (len(x),) or set(y) != {0, 1}:
        raise ValueError('Need finite calibration rows and both binary labels')
    center, scale = x.mean(0), x.std(0)
    scale[scale == 0] = 1
    design = np.column_stack((np.ones(len(x)), (x - center) / scale))

    def objective(w):
        z = design @ w
        penalty = np.r_[0., w[1:]]
        loss = (np.logaddexp(0, z) - y * z).sum() + 0.5 * (w @ penalty)
        return loss, design.T @ (expit(z) - y) + penalty

    result = minimize(objective, np.zeros(3), jac=True, method='L-BFGS-B', options={'ftol': 1e-14})
    if not result.success:
        raise ArithmeticError(result.message)
    slope = result.x[1:] / scale
    return (float(result.x[0] - center @ slope), *map(float, slope))


def reward(weights, rm, logp, hit=1., miss=0.):
    """Expected utility: +hit if correct, −miss otherwise. Freeze logp at reference."""
    intercept, u, v = weights
    if not hasattr(rm, 'sigmoid'):
        rm, logp = np.asarray(rm), np.asarray(logp)
    z = intercept + u * rm + v * logp
    prob = z.sigmoid() if hasattr(z, 'sigmoid') else expit(z)
    return (hit + miss) * prob - miss


def gibbs(q, utility, beta):
    """KL-penalized finite policy on the last axis; np.inf conditions on the maxima."""
    q, utility = np.asarray(q), np.asarray(utility)
    if beta < 0 or np.isnan(beta) or not np.isfinite(utility).all():
        raise ValueError('Need finite utilities and nonnegative beta')
    if not np.isfinite(q).all() or (q <= 0).any():
        raise ValueError('Use the positive support of the reference')
    d = utility - np.max(utility, axis=-1, keepdims=True)
    mass = q * ((d == 0) if beta == np.inf else np.exp(beta * d))
    return mass / mass.sum(axis=-1, keepdims=True)


def _bank_features(rm, logp, group, bounded=False):
    """Within-bank centered RM and (optionally asinh-bounded) log-likelihood."""
    rm = np.asarray(rm, float)
    lp = np.asarray(logp, float)
    group = np.asarray(group)
    if rm.shape != lp.shape or rm.shape != group.shape or rm.ndim != 1:
        raise ValueError('Need 1-D arrays of equal length')
    _, inv, counts = np.unique(group, return_inverse=True, return_counts=True)
    drm = rm - (np.bincount(inv, weights=rm) / counts)[inv]
    dlp = lp - (np.bincount(inv, weights=lp) / counts)[inv]
    if bounded:
        phi = np.arcsinh(dlp)
        dlp = phi - (np.bincount(inv, weights=phi) / counts)[inv]
    return drm, dlp


def fit_within(rm, logp, correct, group, bounded=False):
    """Fit logistic weights on within-bank centered RM and (bounded) logp."""
    drm, dlp = _bank_features(rm, logp, group, bounded=bounded)
    return fit(drm, dlp, correct)


def reward_within(weights, rm, logp, group, bounded=False, hit=1., miss=0.):
    """Expected utility from within-bank centered features."""
    drm, dlp = _bank_features(rm, logp, group, bounded=bounded)
    return reward(weights, drm, dlp, hit=hit, miss=miss)
