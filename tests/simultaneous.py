"""Exact certificate checks for two readers of two binary samples.

The paper proves the statement for all quantum strategies by a signed sum
of norms. This checks every matrix identity on the parameter basis over
the rationals, and enumerates every symmetric deterministic strategy on
a parameter grid as a separate negative test of the upper envelope.
"""
from fractions import Fraction as F
from itertools import product
import json
import sympy as sp

if not __debug__:
    raise RuntimeError("Run without -O")

G = range(4)
C = sp.Matrix
T = C([[-1, -1, -1], [1, 0, 0], [0, 1, 0], [0, 0, 1]])
A, B, c, d = sp.symbols('A B c d', real=True)
h = B+c-A/2
ell = A+h
top = A-2*c-4*d


def matrices():
    v = [A, B, c, d, top]
    weights = [C([[v[i.bit_count()+j.bit_count()] if (i^j)==s else 0
                   for j in G] for i in G]) for s in G]
    p1 = C([[h/2, 0, 0, d+h/2],
            [0, 2*B, A/2-c, B+d],
            [0, A/2-c, 0, 0],
            [d+h/2, B+d, 0, 2*d+h/2]])
    p3 = C([[0, 0, 0, 0], [0, 0, 0, c], [0, 0, 0, c], [0, c, c, 2*c]])
    p = [sp.zeros(4), p1, p1.extract([0, 2, 1, 3], [0, 2, 1, 3]), p3]
    x, y, z = c+2*d+h, A-2*c+h, A/2+2*d+h
    l = C([[ell, B, B, x], [B, ell, y, z], [B, y, ell, z], [x, z, z, ell]])
    return l, [x+y for x, y in zip(weights, p, strict=True)], p, weights


def gram(v):
    return C(v)*C(v).T


def sign(i, j):
    return (-1)**((i&j).bit_count())


def identities():
    l, k, p, weights = matrices()
    f = C([[sign(i, j) for j in G] for i in G])
    assert f@f.T == 4*sp.eye(4)
    for v, x, y in product(G, repeat=3):
        assert sign(v, x^y) == sign(v, x)*sign(v, y)
    for r in G:
        w = sum((k[j]*sign(r, j) for j in G), sp.zeros(4))
        if r == 0:
            assert (l-w-(c-h)*gram([0, 1, -1, 0])).expand().is_zero_matrix
        else:
            v = [1, -1, 0] if r==3 else [1, 1, 0]
            assert (T.T@(l-w)@T - (c+h if r==3 else c)*gram(v)).expand().is_zero_matrix
        m = 2*c if r in (0, 3) else c
        n = [c+h, 2*c, 2*c, c-h][r]
        want = 2*A*gram([1, 1, 1])+m*gram([1, 1, 0])+n*gram([1, -1, 0])+2*top*gram([0, 0, 1])
        assert (T.T@(l+w)@T-want).expand().is_zero_matrix
        assert l[r,r] == ell
    # Independent direct comparison against the full matrices, no compressed signs.
    lfull=sp.diag(*([l]*4))
    kfull=sp.Matrix.vstack(*(sp.Matrix.hstack(*(k[x^y] for y in G)) for x in G))
    ft = sp.kronecker_product(f, sp.eye(4))/2
    for j in (-1,1):
        got = ft@(lfull+j*kfull)@ft.T
        want = sp.diag(*(l + j*sum((k[i]*sign(i,t) for i in G), sp.zeros(4)) for t in G))
        assert (got-want).expand().is_zero_matrix
    for target, expected in [([0, 1, 2, 3], 4*A), ([0, 0, 0, 3], 4*ell),
                              ([0, 0, 0, 0], 4*ell)]:
        vec=C([int(t == (i^j)) for i,t in enumerate(target) for j in G])
        assert (vec.T@kfull@vec)[0].expand() == (4*ell).expand()
        score = sum(weights[a^b][a^target[a],b^target[b]] for a,b in product(G, repeat=2))
        assert score.expand() == expected.expand()
    # In the cone h>=0, c-h>=0, d>=0, top>=0.
    # Express all bonus entries as nonnegative combinations of independent variables.
    m, n, w = sp.symbols("m n w")
    sub={c:m+n, A:2*(m+n)+4*d+w, B:m+2*d+w/2}
    for mat in p:
        for e in mat:
            assert all(x>=0 for x in sp.Poly(e.subs(sub),m,n,d,w).coeffs())
    # Verify payoff entries without relying on the orbit convention.
    for a,b,x,y in product(G, repeat=4):
        val = weights[a^b][a^x, b^y]
        expected = ([A,B,c,d,top][(a^x).bit_count()+(b^y).bit_count()] if x==y else 0)
        assert val == expected
    return "every transformed matrix and bonus coefficient agrees symbolically"


def histogram(f):
    coef=[0]*5
    for a, b in product(G,repeat=2):
        if f[a]==f[b]:
            coef[(a^f[a]).bit_count()+(b^f[b]).bit_count()]+=1
    return tuple(coef)


def trials():
    profiles=set(map(histogram, product(G, repeat=4)))
    for j in range(151):
        t=F(j,150)
        actual=max(sum(z*t**k for k,z in enumerate(p)) for p in profiles)
        predicted=max(4, 1+(1+2*t)**2, (1+t)**4)
        assert actual==predicted
    return "exhaustive deterministic checks on a rational grid agree"


def exact_example():
    # A second enumeration allows the two response maps to differ.
    # At p = 2/7 each 2-bit channel has common denominator 49.
    laws = [[5**(2-(x^a).bit_count())*2**(x^a).bit_count() for a in G] for x in G]
    assert all(sum(row) == 49 for row in laws)
    scores = {f: tuple(sum(laws[x][a] for a in G if f[a] == x) for x in G)
              for f in product(G, repeat=4)}
    def joint(left, right):
        return sum(a*b for a, b in zip(left, right, strict=True))
    opt = max(joint(left, right) for left in scores.values() for right in scores.values())
    def value(key):
        return F(joint(scores[key], scores[key]), 4*49**2)
    assert value((0, 0, 0, 0)) == F(1, 4)
    assert value((0, 1, 2, 3)) == F(625, 2401)
    assert value((0, 0, 0, 3)) == F(1325, 4802) == F(opt, 4*49**2)
    return str(F(opt, 4*49**2))


if __name__ == "__main__":
    print(json.dumps({'two_bit_certificate':identities(), 'finite_sweep':trials(),
                      'exact_example':exact_example()},indent=2))
