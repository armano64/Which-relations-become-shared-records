"""Exact verification of the two- and three-snapshot decoders and its finite bounds.

Enumerate the 4 flags for each arm, then all arm status vectors for the
eight arms of a height-two module. Enumerate full interior paths on the
selected branch for each choice of measurement lags. This uses only Python
integers and fractions. The separate demo in 'turnover_run.py' exercises the
actual large graph with pseudorandom draws.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod, isqrt
import json

if not __debug__:
    raise RuntimeError("Run without -O")

ORDERS = ((0,1,2), (1,0,2), (2,1,0))


def root_up(x, d=10**14):
    m = isqrt(x.numerator*d*d//x.denominator)
    return F(m+(m*m*x.denominator != x.numerator*d*d), d)


def selection():
    # A status of 3 means no usable observation. Every arm uses one
    # terminal flag at the requested time and three interior flags.
    arm = Counter()
    for outer, *inner in product((0,1), repeat=4):
        time = (inner.index(1) if outer and any(inner) else 3)
        arm[time] += prod(3 if x else 2 for x in [outer]+inner)
    assert sum(arm.values()) == 5**4
    lags = Counter()
    for status in product(range(4), repeat=8):
        # First two paths lead from the left, next two from the right.
        # Choose one ready arm on each side in each branch, then the first
        # branch that can serve both ends. Use the earlier flag on each side.
        pair = [tuple(min(status[j:j+2]) for j in (i,i+2)) for i in (0,4)]
        a,b = min(pair,key=max)
        lags[(a,b) if max(a,b)<3 else None] += prod(arm[s] for s in status)
    assert sum(lags.values()) == 5**32
    return {x:F(w,5**32) for x,w in lags.items()}


def reliability(when, left, right):
    # Three inner vertices on a four-link path, at all three times.
    # The two terminal signs are fixed to an unequal pair.
    total = den = 0
    for w in product((-1,1),repeat=9):
        x,y,z = w[:3],w[3:6],w[6:]
        prob = prod(999 if sig[t]==sig[t+1] else 1
                    for sig in (x,y,z) for t in (0,1))
        result = (1*x[when]) * (x[left]*y[left]) * (y[right]*z[right]) * (z[when]*-1)
        total += prob*(-1)*result
        den += prob
    assert den == 8*1000**6
    v = F(total,den)
    span = max(when,left,right) - min(when,left,right)
    assert v == F(499,500)**(2*span)
    return v


def gate(k):
    r = F(3,5)*(1-F(2,5)**k)
    return 1-(1-(1-(1-r)**2)**2)**2


def exact():
    dist = selection()
    for k in (1,2,3):
        assert sum(w for t,w in dist.items() if t and max(t)<k) == gate(k)
    actual = []
    for order in ORDERS:
        t = order[0]
        z = dist[None]
        for lags, w in dist.items():
            if lags is not None:
                u = reliability(t, order[lags[0]], order[lags[1]])
                z += w*root_up(1-u*u)
        actual.append(z)
        assert z < F(151,1000)
    assert 1-F(499,500)**4 <= F(90,1000)**2
    assert 1-F(499,500)**8 <= F(127,1000)**2
    z = 1-gate(3)+F(90,1000)*(gate(2)-gate(1))+F(127,1000)*(gate(3)-gate(2))
    assert max(actual) <= z < F(151,1000)
    approx2=[]
    for i in [0,1]:
        z2=1-gate(2)
        for lags, weight in dist.items():
            if lags is not None and max(lags)<2:
                a,b=lags
                u=reliability(i,i^a,i^b)
                z2+=weight*root_up(1-u*u)
        approx2.append(z2)
    z2=1-gate(2)+F(90,1000)*(gate(2)-gate(1))
    assert max(approx2)<=z2<F(208,1000)
    # Squaring the exact fraction eight times (two nested squares per
    # level) remains practical. For the next five levels use the estimate.
    p=F(3,5)
    for _ in range(8):
        p=1-(1-p*p)**2
    assert p < F(15,100)
    one=F(3,10)**32/4
    assert one < F(5,10**18)
    rows={}
    for t,vals,x,cap,ub in [(2,approx2,z2,F(208,1000),F(1,10**7)),
                            (3,actual,z,F(151,1000),F(6,10**15))]:
        stages=[cap]
        for _ in range(6):
            cap=(2*cap-cap**2)**2
            stages.append(cap)
        bound=t*32**2*cap/2
        assert bound<ub
        rows[t]=dict(affinity_by_order=[float(v) for v in vals],
                     certified_affinity_upper=str(x),
                     six_steps_display=[float(v) for v in stages],
                     joint_failure_upper_at_13=str(ub),
                     expression_display=float(bound))
    return dict(availability=[str(gate(k)) for k in (1,2,3)],
                first_eight=float(p), advantage_upper_at_13=str(one),
                results=rows)


if __name__ == "__main__":
    print(json.dumps(exact(), indent=2))
