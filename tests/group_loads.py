"""Compare multigroup allocations against the general profile linear program.

The complete profile program enumerates all supports and imposes a separate
fractional covering constraint for every distinguishing change of answer.
The compressed program only splits each group's demand across complementary
paths. Also solve the dual over edge prices and test the pairwise inequalities
in the cases where the paper proves they suffice.
"""
from itertools import combinations
import json
from math import log
from random import Random
import numpy as np
from scipy.optimize import linprog
from selection import crossing, cut, cycle

if not __debug__:
    raise RuntimeError("Run without -O")


def solve(obj, eq=(), ub=(), rhs=None):
    n = len(obj)
    equal, amounts, lower = [], [], []
    for row, b in eq:
        v = [0.]*n
        for j,q in row:
            v[j] += q
        equal.append(v)
        amounts.append(b)
    for row in ub:
        v = [0.]*n
        for j,q in row:
            v[j] += q
        lower.append(v)
    res = linprog(obj, lower, [0.]*len(lower) if rhs is None else rhs,
                  equal or None, amounts or None, method="highs")
    assert res.success, res.message
    assert max(res.x @ np.array(lower).T -
               (np.zeros(len(lower)) if rhs is None else np.array(rhs))) < 1e-7
    return res.fun


def base(n, groups, rates, a, lam):
    equiv, bounds = [], []
    loads = [[] for _ in range(n)]
    free = 0
    for subset, rate in zip(groups, rates, strict=True):
        w = [cut(2*i,cycle(n)) for i in range(2**(n-1))]
        masks = crossing(cycle(n), [(u & subset).bit_count()%2 for u in w])
        support = []
        for f in range(1, 1<<n):
            if not all(f & k for k in masks):
                continue
            ps = free
            support.append((ps, 1))
            free += 1
            y = {}
            for e in range(n):
                if f >> e & 1:
                    y[e] = free
                    free += 1
                    bounds.append([(y[e],1), (ps,-1)])
                    loads[e] += [(ps, a/(a+lam)), (y[e],lam/(a+lam))]
            for k in masks:
                bounds.append([(ps,1)]+[(y[e],-1) for e in y if k>>e&1])
        equiv.append((support, rate))
    bounds.extend(row+[(free,-1)] for row in loads)
    return solve([0]*free+[1],equiv,bounds)


def simplified(n, groups, rates):
    m = len(groups)
    return solve([0]*(2*m)+[1], [([(2*i,1),(2*i+1,1)],x) for i,x in enumerate(rates)],
                 [[(2*m,-1)]+[(2*j+(g>>e&1),1) for j,g in enumerate(groups)] for e in range(n)])


def price(n, groups, rates):
    sides = [[(n+j,1)]+[(e,-1) for e in range(n) if (g>>e&1)==b]
             for j,g in enumerate(groups) for b in (0,1)]
    return -solve([0]*n+[-x for x in rates], [([(e,1) for e in range(n)],1)], sides)


def run():
    rng = Random(19)
    gaps = []
    for n in [4,6]:
        a = log(n//2,2)
        for groups in [*combinations(range(1,2**(n-1)),2)] if n==4 else [rng.sample(range(1,32),2) for _ in range(8)]:
            r = [rng.randrange(1,61)/60 for _ in groups]
            c = sum(r)/2
            for lam in [0., 1., 3.5]:
                gaps += [abs(c-value) for value in (base(n,groups,r,a,lam),
                                                     simplified(n,groups,r),price(n,groups,r))]
        for _ in range(9):
            groups = [2**e for e in range(n)]
            r = [rng.randrange(1,61)/60 for _ in groups]
            c = sum(sorted(r,reverse=True)[:2])/2
            for lam in [0., 1., 3.5]:
                gaps += [abs(c-value) for value in (base(n,groups,r,a,lam),
                                                     simplified(n,groups,r),price(n,groups,r))]
            groups = rng.sample(range(1, 2**(n-1)), n)
            c = base(n,groups,r, a, 1.4)
            gaps += [abs(c-value) for value in (simplified(n,groups,r),price(n,groups,r))]
    assert max(gaps) < 1e-7
    # All pairs feasible is insufficient for three arbitrary parities.
    ex = [1,3,5]
    assert all(abs(base(4,g,[.5]*2,1.,1.)-.5)<1e-7 for g in combinations(ex,2))
    assert abs(base(4,ex,[.5]*3,1.,1.)-.75)<1e-7
    return dict(max_absolute_discrepancy=max(gaps),
                edge_sign_budgets=[base(4,[1,2,4,8],[.5]*4,1.,1.)],
                three_parity_bottleneck=base(4,ex,[.5]*3,1.,1.))


if __name__=="__main__":
    print(json.dumps(run(), indent=2))
