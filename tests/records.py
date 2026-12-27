"""End-to-end checks for 'When a relation becomes a shared record'.

The first test enumerates hidden assignments and raw reports with exact
fractions, including fragments sharing hidden vertices. The second constructs
the monitored logical states and all channels for a four-qubit cell. The
other tests exercise the constructive lower bound and actual small optima.
Run python -Werror src/records.py. No sampling for the combinatorial tests.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product, combinations
import math
import json
import numpy as np

if not __debug__:
    raise RuntimeError("Run without -O")

BIT = (-1, 1)
E = ((0, 2), (2, 1), (0, 3), (3, 1))


def labels(k):
    return product(BIT, repeat=k)


def single(a, u):
    # a list of (observed magnitude, probability) pairs
    return [((v, y), w*(1+y*v*u)/2)
            for v, w in a for y in BIT if 1+y*v*u]


def const(n, d=1):
    return [(F(n, d), F(1))]


def enumerate_raw(edges, laws):
    nv = 1 + max(max(e) for e in edges)
    raw = defaultdict(F)
    for suffix in labels(nv-1):
        x = (1,)+suffix
        bits = [x[i]*x[j] for i, j in edges]
        for row in product(*(single(a, u) for a, u in zip(laws, bits, strict=True))):
            y, probs = zip(*row)
            raw[x[1], y] += math.prod(probs)/2**(nv-1)
    assert sum(raw.values()) == 1
    return dict(raw)


def local(y, part):
    return tuple(y[j] for j in part)


def marginals(raw, parts):
    tables = [defaultdict(F) for _ in parts]
    for (p, y), w in raw.items():
        for t, f in zip(tables, parts, strict=True):
            t[p, local(y, f)] += 2*w
    return tables


def erase_test(edges, laws, parts):
    flat = [i for f in parts for i in f]
    assert len(set(flat)) == len(flat)
    raw = enumerate_raw(edges, laws)
    tables = marginals(raw, parts)
    u = [sum(max(F(0), t[1, y]-t[-1, y])
             for y in {y for p, y in t}) for t in tables]
    masks, erased = defaultdict(F), defaultdict(F)
    posts = [defaultdict(F) for _ in parts]
    joint, raw_joint = defaultdict(F), defaultdict(F)
    n = len(parts)
    for (p, y), w in raw.items():
        local_y = tuple(local(y, f) for f in parts)
        raw_joint[p, local_y] += 2*w
        qs, ms = [], []
        for j, (t, v) in enumerate(zip(tables, local_y, strict=True)):
            a, b = t[p, v], t[-p, v]
            ms.append(p*(a-b)/(a+b))
            posts[j][p, ms[-1]] += 2*w
            qs.append(min(a, b)/a)
        joint[p, tuple(ms)] += 2*w
        for mask in product((False, True), repeat=n):
            b = w*math.prod(q if e else 1-q for e, q in zip(mask, qs, strict=True))
            if b:
                masks[p, mask] += 2*b
                for j, e in enumerate(mask):
                    if e:
                        erased[p, mask, j, local_y[j]] += b
    # Marginal ignorance even conditional on all other reader flags.
    assert all(erased.get((-p, mask, j, v), 0) == w
               for (p, mask, j, v), w in erased.items())
    for p in BIT:
        for m in product((False, True), repeat=n):
            assert masks.get((p, m), 0) == math.prod(
                1-v if e else v for e, v in zip(m, u, strict=True))
    assert all(w == math.prod(t[p, v] for t, v in zip(posts, ms, strict=True))
               for (p, ms), w in joint.items())
    dep = any(w != math.prod(t[p, v] for t, v in zip(tables, ys, strict=True))
              for (p, ys), w in raw_joint.items())
    def affinity(t):
        return math.fsum(math.sqrt(t.get((1, y), 0)*t.get((-1, y), 0))
                         for y in {y for p, y in t})
    assert affinity(raw)*2 <= math.prod(affinity(t) for t in tables)+1e-12
    return {'raw_dependent_given_input': dep, 'u': list(map(str, u)),
            'joint_success_bound': str((1+math.prod(u))/2)}


def all_strategies():
    # Two serial chains passing through the SAME middle vertex. Thus each
    # reader has two input reports (four values) and a binary action.
    e = E[:2]*2
    raw = enumerate_raw(e, [const(3, 4), const(2, 3), const(1, 2), const(7, 8)])
    alphabet = list(labels(2))
    game = np.zeros((2, 4, 4), dtype=int)
    denom = math.lcm(*[v.denominator for v in raw.values()])
    for (p, y), w in raw.items():
        t = tuple(yi[1] for yi in y)
        game[int(p == 1), alphabet.index(t[:2]),
             alphabet.index(t[2:])] += int(denom*w)
    strategies = np.array(list(product((0, 1), repeat=4)))
    a = strategies @ game[1] @ strategies.T
    b = (1-strategies) @ game[0] @ (1-strategies).T
    best = F(int((a+b).max()), denom)
    upper = (1+F(3, 4)*F(2, 3)*F(1, 2)*F(7, 8))/2
    assert best <= upper
    # For binary answers the non-signalling optimum equals this optimum:
    # condition on inputs. The masses of ++ and -- are bounded by the
    # corresponding minima of the two marginals. One shared uniform attains
    # both minima, hence a deterministic strategy attains at least as much.
    return {'best_joint': str(best), 'mask_bound': str(upper)}


def correlations():
    mix = [(F(1), F(1, 5)), (F(3, 4), F(3, 5)), (F(0), F(1, 5))]
    rates = [mix, const(3, 5), const(11, 12), const(3, 4),
             const(7, 8), const(7, 9), const(2, 3), mix]
    r = erase_test(E*2, rates, [range(4), range(4, 8)])
    assert r['raw_dependent_given_input']
    t = erase_test(E[:2]*3, rates[:6], [(0, 1), (2, 3), (4, 5)])
    assert t['raw_dependent_given_input']
    v = erase_test(E*2, rates, [(0, 1, 2), (4, 3, 6, 5), (7,)])
    assert '0' in v['u']
    return {'mixed': r, 'three_readers': t, 'nonpath': v, 'binary_game': all_strategies()}


def logical():
    strings = list(labels(4))
    code = np.zeros((16, 2))
    for x in labels(3):
        v = (1,)+x
        code[strings.index(tuple(v[i]*v[j] for i, j in E)), int(v[1] == 1)] = .5
    np.testing.assert_allclose(code.T@code, np.eye(2))
    # Direct partial trace of all logical matrices at single physical sites.
    for k in range(4):
        flat = np.moveaxis(code.reshape((2,)*5), k, 0).reshape(2, 8, 2)
        for i, j in product(range(2), repeat=2):
            np.testing.assert_allclose(flat[:, :, i] @ flat[:, :, j].T,
                                       .5*np.eye(2)*(i == j))
    a = [F(2, 3), F(3, 4), F(6, 7), F(5, 6)]
    raw = enumerate_raw(E, [[(v, F(1))] for v in a])
    rec = np.zeros((4, 4))
    z, total, maxgap = 0., 0., 0.
    rng = np.random.default_rng(574)
    for y in strings:
        prob = np.prod((1+np.asarray(a, float)*np.array(strings)*y)/2, axis=1)
        images = np.sqrt(prob[:, None])*code
        w = np.array([float(2*raw[p, tuple(zip(a, y))]) for p in BIT])
        np.testing.assert_allclose(images.T@images, np.diag(w), atol=1e-15)
        recovery = (images/np.sqrt(w)).T
        k = recovery@images
        # Factorized input images, branchwise exact recovery on their span.
        rec += np.kron(k, k)
        z += math.sqrt(math.prod(w))
        total += np.trace(k)**2/4
        # Negative control: test arbitrary subsequent CPTP channels, no
        # branch can exceed the optimum even with multiple Kraus matrices.
        for _ in range(50):
            q, _ = np.linalg.qr(rng.normal(size=(8, 2))+1j*rng.normal(size=(8, 2)))
            score = sum(abs(np.trace(v@k))**2 for v in q.reshape(4, 2, 2))/4
            maxgap = max(maxgap, score - np.trace(k)**2/4)
    np.testing.assert_allclose(rec, np.diag([1., z, z, 1.]), atol=1e-14)
    assert abs(total-(1+z)/2)<1e-14 and maxgap<1e-14
    assert abs(z-math.sqrt(1-.5**2)*math.sqrt(1-(5/7)**2)) < 1e-14
    return {'recovered_coherence': z, 'entanglement_fidelity': total,
            'max_random_excess_clipped': maxgap}


def million():
    f = F(1, 10)
    for _ in range(5):
        f = (f*(2-f))**2
    assert f < F(6541, 10**18)
    error = 10**6 * 32**2*f/2
    assert error < F(335, 10**8)
    assert (4*f)**32 * 10**434 < 4
    return {'module_erasure': float(f), 'joint_failure_bound': float(error),
            'coherence_less_than': '1e-434'}


if __name__ == '__main__':
    print(json.dumps({'million': million(), 'masks': correlations(), 'qubit': logical()},
                     indent=2))
