"""Small independent checks of the estimators, decision rule, and turn detector."""
import itertools
import math
import unittest

import numpy as np

from analyze import witness
from calibrated_pessimism import fit, fit_within, gibbs, reward, reward_within
from policy import DRAWS, NS, Banks


class Decisions(unittest.TestCase):
    def test_first_tie(self):
        q = np.array([.1, .3, .4, .2])
        f = np.array([1., 2., 0., 2.])
        banks = Banks([4], q, np.array([0, 0, 1, 1]), f)
        p = banks.blocks(f).bon(False)
        for j, n in enumerate(NS[:3]):
            expected = np.zeros(4)
            for seq in itertools.product(range(4), repeat=n):
                expected[max(seq, key=f.__getitem__)] += q[list(seq)].prod()
            np.testing.assert_allclose(expected, p[j], atol=1e-14, rtol=0)
        tilt = banks.tilt(f)
        for beta in (0., .1, 1., 10., np.inf):
            np.testing.assert_allclose(tilt.at(beta), gibbs(q, f, beta))
        np.testing.assert_allclose(tilt.cap(-np.log(.5)), [0, .6, 0, .4], atol=1e-14)
        np.testing.assert_allclose(banks.metrics(tilt.cap(.25))[0, 2], .25, atol=1e-12)

    def test_without_replacement(self):
        # Three distinct answers, two tied at the top. Include one singleton bank.
        q = np.array([509, 2, 1, DRAWS]) / DRAWS
        f = np.array([0., 1., 1., -1.])
        b = Banks([3, 1], q, np.array([0, 1, 0, 1]), f)
        p = b.blocks(f).bon(True)
        for j, n in enumerate(NS):
            low = math.comb(DRAWS - int(n), 3) / math.comb(DRAWS, 3)
            np.testing.assert_allclose(p[j], [low, (1 - low)*2/3, (1 - low)/3, 1.], atol=1e-14)
        np.testing.assert_allclose(b.tilt(f).cap(0), q)
        np.testing.assert_allclose(b.tilt(f).cap(np.array([7., .1])), [0., 2/3, 1/3, 1.])

    def test_shape(self):
        # Hand witness in the companion note, §8, not fit to any experiment.
        q = np.array([64, 64, 16, 1]) / 145
        r = np.array([0., 1., 0., 1.])
        f = np.arange(1., 5.)
        for n, sign in [(1, 1), (4, -1), (32, 1)]:
            p = lambda k: np.diff(np.r_[0., np.cumsum(q)**k]) @ r
            self.assertGreater(sign * (p(n + 1) - p(n)), 0)
        for x, sign in [(2, 1), (4, -1), (8, 1)]:
            p = gibbs(q, f, np.log(x))
            self.assertGreater(sign * (p @ (r * f) - (p @ r) * (p @ f)), 0)
        self.assertTrue(witness([.1, .2, .19, .18, .3, .1], '+-+-'))
        self.assertFalse(witness([.1, .2, .199, .8], '+-+'))

    def test_prior_and_costs(self):
        rm = np.tile([-1., 1.], 10)
        w = fit(rm, np.zeros_like(rm), rm > 0)
        post = reward(w, rm, np.zeros_like(rm))
        self.assertTrue((post[rm > 0] > .5).all())
        self.assertEqual(w[2], 0.)
        np.testing.assert_allclose(reward(w, rm, np.zeros_like(rm), 1, 2), 3*post - 2)
        with self.assertRaises(ValueError):
            fit(rm, rm, np.ones_like(rm))

    def test_within_prompt_shift_invariance(self):
        # Prompt-level RM offsets should not change within-prompt centered fits or scores.
        group = np.repeat(np.arange(10), 4)
        base_rm = np.tile([-1., -.2, .3, 1.2], 10)
        offsets = np.repeat(np.linspace(-20., 20., 10), 4)
        lp = np.tile([-8., -2., -.5, -.1], 10)
        y = np.tile([0, 0, 1, 1], 10)
        for bounded in (False, True):
            w0 = fit_within(base_rm, lp, y, group, bounded=bounded)
            w1 = fit_within(base_rm + offsets, lp - offsets, y, group, bounded=bounded)
            np.testing.assert_allclose(w0, w1, atol=1e-12, rtol=0)
            u0 = reward_within(w0, base_rm, lp, group, bounded=bounded)
            u1 = reward_within(w1, base_rm + offsets, lp - offsets, group, bounded=bounded)
            np.testing.assert_allclose(u0, u1, atol=1e-12, rtol=0)


if __name__ == '__main__':
    unittest.main()
