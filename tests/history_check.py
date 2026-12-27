"""Independent checks of the three-observation example and the duration formula.

This uses explicit vote trajectories and one-dimensional normal integration.
It never calls majority_memory.py or the Gaussian stability computations.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import json
from math import asin, ceil, erf, exp, isclose, log, pi, sqrt
from scipy.integrate import quad
from scipy.optimize import brentq

if not __debug__:
    raise RuntimeError("Run without -O")


def finite_windows():
    # In the example, each disjoint pair product has lag-one correlation 1/2.
    # A single vote has fair initial sign and independently changes with prob. 1/4.
    # Each trajectory has denominator 2*4*4=32.
    paths = [(i, j, k, (3 if i == j else 1)*(3 if j == k else 1))
             for i, j, k in product((0, 1), repeat=3)]
    assert sum(w for *_, w in paths) == 32
    hist = {(0, 0, 0): 1}
    rows = {}
    for n in range(1, 32):
        new = defaultdict(int)
        for (a, b, c), count in hist.items():
            for i, j, k, weight in paths:
                new[a+i, b+j, c+k] += weight*count
        hist = new
        if n not in (1, 3, 7, 15, 31):
            continue
        obs = defaultdict(int)
        for (a, b, c), count in hist.items():
            obs[2*a > n, 2*b > n, 2*c > n] += count
        assert sum(obs.values()) == 32**n
        for (a, b, c), count in obs.items():
            assert count == obs[not a, not b, not c] == obs[c, b, a]
        def prob(test):
            return F(sum(w for path, w in obs.items() if test(*path)), 32**n)
        p1 = prob(lambda x, y, z: x == y)
        p2 = prob(lambda x, y, z: x == z)
        mrk = p1**2 + (1-p1)**2
        rep = prob(lambda x, y, z: x == y == z)/p1
        chg = prob(lambda x, y, z: x != y == z)/(1-p1)
        assert p2 == p1*rep + (1-p1)*(1-chg)
        if n == 1:
            assert p2 == mrk and rep == chg == p1
        else:
            assert p2 > mrk and rep > p1 > chg
        rows[str(n)] = {key: str(val) for key, val in zip(
            ('agree1', 'agree2', 'memoryless2', 'repeat_after_repeat',
             'repeat_after_change'), (p1, p2, mrk, rep, chg), strict=True)}
    return rows


def normal_windows():
    # Condition on the middle latent normal. The preceding and following
    # normals then have independent conditional law N(z/2,3/4).
    def triple(i, j, k):
        def density(z):
            q = erf(z/sqrt(6))
            return (1+i*j*q)*(1+j*k*q)*exp(-z*z/2)/(4*sqrt(2*pi))
        value, err = quad(density, 0, 14, epsabs=1e-14, epsrel=1e-13)
        assert err < 1e-12
        return value
    obs = {key: triple(*key) for key in product((-1, 1), repeat=3)}
    c1, c2 = 1/3, (2/pi)*asin(1/4)
    assert abs(sum(obs.values()) - 1) < 1e-13
    for (i, j, k), p in obs.items():
        assert abs(p - (1 + c1*(i*j+j*k) + c2*i*k)/8) < 1e-13
    def prob(test):
        return sum(w for key, w in obs.items() if test(*key))
    p1 = prob(lambda x, y, z: x == y)
    p2 = prob(lambda x, y, z: x == z)
    mrk = p1**2 + (1-p1)**2
    rep = prob(lambda x, y, z: x == y == z)/p1
    chg = prob(lambda x, y, z: x != y == z)/(1-p1)
    assert abs(mrk-5/9) < 1e-13 and p2 > mrk and rep > chg
    assert [round(100*p, 2) for p in (p1, p2, mrk, rep, chg)] == [
        66.67, 58.04, 55.56, 68.53, 62.94]
    return dict(agree1=p1, agree2=p2, memoryless2=mrk,
                repeat_after_repeat=rep, repeat_after_change=chg)


def duration_check():
    # Test the rate expressions only. They do not give exact finite reader counts.
    rows = []
    for m, eps, alpha in product((4, 64, 8192), (.25, .01, 1e-8), (1, 2, 3, 4, 5, 7, 9)):
        d = max(0, (alpha-1)/2)
        def gain(t):
            g = log(t/eps)
            M, H = max(m, g), max(m/t, g)
            J = (M*t*H**d/eps)**(1/(1+d))
            return M/min(M, J)
        # Solve in T independently of the expression involving h_0.
        t0 = brentq(lambda t: t*log(t/eps)-m, eps, 2*m)
        h0 = m/t0
        assert isclose(h0*exp(h0), m/eps, rel_tol=1e-9)
        best = max(gain(t) for t in range(1, 2*m+1))
        upper = 1 if d <= 1 else max(1, (eps*t0**(d-1))**(1/(d+1)))
        if d > 1 and t0 >= 1:
            assert isclose(gain(t0), upper, rel_tol=1e-9)
        assert best <= upper*(1+1e-9)
        assert best <= 2*gain(ceil(t0))*(1+1e-9)
        if alpha == 5 and eps == .25:
            rows.append(dict(m=m, duration=ceil(t0), integer_best=best,
                             rounded_gain=gain(ceil(t0)), upper=upper))
    return rows


if __name__ == '__main__':
    print(json.dumps({'finite': finite_windows(), 'limiting': normal_windows(),
                      'duration_examples': duration_check()}, indent=2))
