"""Finite witnesses for the insufficiency of aggregate experiments.

All comparisons except the optional linear optimizations use exact integers
or rationals. A mask labels cyclic edge words, least significant bit first.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import json
from math import comb, log

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

TRUTH = [0x035FFC50, 0xFC330C3C]


def words(n):
    return [k for k in range(2**n) if k.bit_count()%2 == 0]


def label(mask, v, n):
    return (mask >> (v & (2**(n-1)-1))) & 1


def spectrum(mask, n):
    w = words(n)
    tab = {v: label(mask,v,n) for v in w}
    hist = [Counter() for _ in range(n+1)]
    for support in range(2**n):
        j = support.bit_count()
        for seen in {v & support for v in w}:
            completions = [v for v in w if (v & support) == seen]
            assert len(completions) == 1 << max(0, n-j-1)
            hist[j][sum(tab[v] for v in completions)] += 1
    for j in range(n+1):
        assert sum(hist[j].values()) == comb(n,j)*2**min(j,n-1)
    return [[(k,c) for k,c in sorted(h.items())] for h in hist]


def channel(mask, n, p):
    """Sum over every word and ternary outcome directly given the target."""
    all_words = words(n)
    assert sum(label(mask,v,n) for v in all_words)*2 == len(all_words)
    obj = Counter()
    for x in product((-1, 0, 1), repeat=n):
        q = sum(bit >= 0 for bit in x)
        cond = [F(0), F(0)]
        for v in all_words:
            if all(bit < 0 or ((v >> j) & 1) == bit for j,bit in enumerate(x)):
                cond[label(mask,v,n)] += F(2,len(all_words))*p**q*(1-p)**(n-q)
        if sum(cond):
            obj[cond[1]/sum(cond)] += sum(cond)/2
    assert sum(obj.values()) == 1
    return obj


def bsc(mask,n,p):
    """Check if this example extends to noisy, non-erased sign observations."""
    obj = Counter()
    for noisy in range(2**n):
        vals = [F(0), F(0)]
        for v in words(n):
            d=(v^noisy).bit_count()
            vals[label(mask,v,n)] += p**d*(1-p)**(n-d)/2**(n-1)
        if sum(vals):
            obj[vals[1]/sum(vals)] += sum(vals)
    assert sum(obj.values()) == 1
    return obj


def invariants(mask,n):
    w = words(n)
    return [u for u in w if all(label(mask,v,n)==label(mask,u^v,n) for v in w)]


def colors(mask,n):
    """Build classes by directly flipping pairs of edges."""
    h = invariants(mask,n)
    return sorted({tuple(j for j in range(n) if ((1<<i)^(1<<j)) in h) for i in range(n)})


def distances(mask,n):
    return sorted(Counter((x^y).bit_count() for x in words(n) if not label(mask,x,n)
                          for y in words(n) if label(mask,y,n)).items())


def check_lp():
    import selection
    out = []
    for m in TRUTH:
        edges = selection.cycle(6)
        ot = [label(m, selection.cut(2*v,edges),6) for v in range(32)]
        for lam in (0, 1, 2):
            k, cost = selection.verify_cycle(ot,6,(log(3,2),lam))
            assert k == len(colors(m,6))
            out.append(dict(mask=hex(m), lam=lam, k=k, cost=cost))
    return out


def verify():
    a,b=TRUTH
    h=spectrum(a,6)
    assert h==spectrum(b,6)
    assert [invariants(m,6) for m in TRUTH]==[[0],[0,33]]
    assert [len(colors(m,6)) for m in TRUTH]==[6,5]
    for p in (F(0), F(1,50), F(1,3), F(1,2), F(4,5), F(1)):
        assert channel(a,6,p)==channel(b,6,p)
    first = sum((i&1)<<i for i in range(8))
    majority = sum((i.bit_count()>=2)<<i for i in range(8))
    assert [len(colors(m,4)) for m in (first,majority)] == [2,4]
    assert all(distances(m,4)[0] == (2,12) for m in (first,majority))
    return dict(
        masks=[hex(m) for m in TRUTH],
        histogram=h, invariants=[invariants(m,6) for m in TRUTH],
        color_classes=[colors(m,6) for m in TRUTH],
        hamming=[distances(m,6) for m in TRUTH],
        posterior_check="equal by exact summation at each erasure parameter tested",
        bsc_tenth_equal=(bsc(a,6,F(1,10))==bsc(b,6,F(1,10))),
        c4=[(hex(m),colors(m,4),distances(m,4)) for m in (first, majority)])


if __name__ == "__main__":
    import sys
    report=verify()
    if "--lp" in sys.argv:
        report["linear_programs"]=check_lp()
    print(json.dumps(report,indent=2))
