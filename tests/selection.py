"""Direct optimization of observer costs without the cycle formula.

Build the cut constraints from all distinct assignments, enumerate all
potential supports, and solve a finite linear program on the probability and
conditional budgets of each support. A separate check derives the support
colors from the invariance subgroup. Uses SciPy HiGHS, independently of the
combinatorial proof in the manuscript.
"""
from functools import lru_cache
from itertools import product
import json
import math
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

if not __debug__:
    raise RuntimeError("Tests require assertions")


def cut(s, edges):
    return sum((((s >> i) ^ (s >> j)) & 1) << k for k, (i, j) in enumerate(edges))


def crossing(edges, output):
    # Fix vertex zero. The table of output labels is indexed by the rest.
    masks = [cut(2*i, edges) for i in range(len(output))]
    return tuple(sorted({a ^ b for i, a in enumerate(masks)
                          for j, b in enumerate(masks) if output[i] != output[j]}))


@lru_cache(None)
def lp(n, cuts, alpha, lam):
    # One mixture weight p_S per support, one variable p_S*y_Se for
    # each selected edge. The last variable is the max expected load.
    # Pointers are built directly from cut masks, not from color classes.
    weights, alloc = {}, {}
    m = 0
    for s in range(2**n):
        if not all(s & c for c in cuts):
            continue
        weights[s] = m
        m += 1
        for e in range(n):
            if s >> e & 1:
                alloc[s, e] = m
                m += 1
    z = m
    cols, rows, vals = [], [], []
    neq = 0

    def add(row):
        nonlocal neq
        for col, val in row:
            cols.append(col)
            vals.append(val)
            rows.append(neq)
        neq += 1

    for s, ps in weights.items():
        for c in cuts:
            add([(ps, 1)]+[(alloc[s, e], -1) for e in range(n) if (s & c) >> e & 1])
    for (s, e), w in alloc.items():
        add([(w, 1), (weights[s], -1)])
    for e in range(n):
        add([(z, -1)]+[(ps, alpha) for s, ps in weights.items() if s >> e & 1]
            + [(idx, lam) for (s, e1), idx in alloc.items() if e == e1])
    obj = np.zeros(m+1)
    obj[-1] = 1
    eq = np.zeros(m+1)
    eq[list(weights.values())] = 1
    a = coo_matrix((vals, (rows, cols)), shape=(neq, m+1)).tocsr()
    sol = linprog(obj, a, np.zeros(neq), eq[None, :], np.ones(1),
                  bounds=(0, None), method="highs")
    assert sol.success, sol.message
    assert max(a@sol.x) < 1e-7
    assert abs(eq@sol.x-1)<1e-7
    return float(sol.fun)


def num_colors(table, n):
    invariant = {i for i in range(len(table))
                 if all(t == table[x ^ i] for x, t in enumerate(table))}
    colors = {min(h ^ ((1 << j)-1) for h in invariant) for j in range(n)}
    return len(colors)


def cycle(n):
    return [(i, (i+1) % n) for i in range(n)]


def color_formula(k, alpha, lam):
    return min((1-1/k)*(alpha+lam), alpha+lam/2)


def verify_cycle(table, n, case):
    k = num_colors(table, n)
    a, lam = case
    constraints = crossing(cycle(n), table)
    val = lp(n, constraints, a, lam)
    expected = color_formula(k, a, lam)
    assert abs(val-expected) < 3e-8, (table, k, val, expected)
    return k, val


def parity_tables():
    n = 4
    a = 1.
    cases = [(a, 0), (a, 1), (a, 1.75), (a, 3)]
    square = {2: set(), 3: set(), 4: set()}
    for table in product((0, 1), repeat=8):
        if len(set(table)) == 1:
            continue
        for pair in cases:
            k, val = verify_cycle(table, n, pair)
            if pair[1] == 1:
                square[k].add(round(1/val, 12))
            parity = all((table[v ^ u] ^ table[0]) == (table[v] ^ table[u])
                         for v in range(8) for u in range(8))
            assert parity == (k == 2)
    assert all(len(x) == 1 for x in square.values())
    return {k: v.pop() for k, v in square.items()}


def larger():
    rng = np.random.default_rng(9204)
    n = 6
    examples = []
    for group in [1, 2, 3, 4, 5]:
        perm = rng.permutation(2**(n-1))
        table = [int((x & ((1 << group)-1))) for x in range(2**(n-1))]
        for t in (table, [table[i] for i in perm]):
            k, v = verify_cycle(t, n, (math.log(3, 2), 1.6))
            examples.append([k, v])
    return examples


def width_three():
    edges = [(0, i+2) for i in range(3)] + [(i+2, 1) for i in range(3)]
    tables = []
    # All even parities on five vertices, and a nonlinear variable.
    for m in range(1, 16):
        t = [(x & m).bit_count() % 2 for x in range(16)]
        tables.append(t)
    tables.append([int(x.bit_count() >= 2) for x in range(16)])
    a = math.log(2, 3)
    rates = [(a+1)/(3*lp(6, crossing(edges, t), a, 1)) for t in tables]
    assert abs(rates[0]-1)<1e-9 and abs(max(rates[1:])-2/3)<1e-9
    return {'terminal': rates[0], 'best_alternative_in_list': max(rates[1:])}


if __name__ == '__main__':
    print(json.dumps({'square_relative_rates': parity_tables(), 'cycle6': larger(),
                      'width_three': width_three()}, indent=2))
