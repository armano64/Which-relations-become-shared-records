"""Exact cross-check of the two-copy game against Theorem 4.3, independent of Lean."""
from itertools import product
from fractions import Fraction
from decimal import Decimal, getcontext
import sympy as sp

words = tuple(product((0, 1), repeat=2))
rules = tuple(product(words, repeat=4))
def profile(alice, bob):
    # Each pair (a,b) can win for at most one x. Charge the four independent
    # channel flips only in that case. No strategy symmetry is assumed.
    counts = [0]*5
    for a, x in zip(words, alice):
        for b, y in zip(words, bob):
            if x == y:
                k = sum(i != j for i,j in zip(x+x, a+b))
                counts[k] += 1
    return tuple(counts)

profiles = {profile(a,b) for a,b in product(rules, repeat=2)}
assert len(rules) == 256
assert (4,0,0,0,0) in profiles
assert (2,4,4,0,0) in profiles
assert (1,4,6,4,1) in profiles
d = 4000
for j in range(2001):
    weights = [j**k * (d-j)**(4-k) for k in range(5)]
    best = max(sum(c*w for c,w in zip(coefs,weights)) for coefs in profiles)
    p = Fraction(j,d)
    asserted = max((1-p)**4, ((1-p**2)**2+(1-p)**4)/4, Fraction(1,4))
    assert Fraction(best, 4*d**4) == asserted, (p,best,asserted)
print('All pairs of 256 deterministic maps agree with the maximum formula at p=j/4000 for j=0,...,2000.')

p = sp.Symbol('p')
low,high = 2-sp.sqrt(3),(sp.sqrt(3)-1)/2
ns = (1-p*p)**2/3
middle = ((1-p*p)**2+(1-p)**4)/4
assert sp.simplify((ns-middle).subs(p,low)) == 0
assert sp.simplify(ns.subs(p,high)-sp.Rational(1,4)) == 0
assert sp.simplify(sp.diff(ns-middle,p)-(1-p)*((1-p)**2-p*(1+p)/3)) == 0
assert sp.simplify(sp.diff(ns,p)+4*p*(1-p**2)/3) == 0
# The bracket is decreasing up to high<1/2. Thus the gap to middle increases.
assert sp.simplify(((1-p)**2-p*(1+p)/3).subs(p,high)) > 0
# middle decreases strictly, crossing 1/4 at one point. Enclose it by bisection.
lo,hi=Fraction(32,100),Fraction(33,100)
def sign(x): return (1-x*x)**2+(1-x)**4-1
assert low<lo<hi<high and sign(lo)>0>sign(hi)
for _ in range(100):
    m=(lo+hi)/2
    if sign(m)>0: lo=m
    else: hi=m
assert sign(lo)>0>=sign(hi)
getcontext().prec = 28
def dec(x): return Decimal(x.numerator)/Decimal(x.denominator)
gap=lambda x:100*((1-x*x)**2/3-Fraction(1,4))
assert gap(lo)-gap(hi)<Fraction(1,10**25)
print(f'Open interval fraction of [0,1/2] = {float(2*(high-low)):.9%}')
print(f'Largest no-signalling minus classical gap = {dec(gap(lo)):.10f} percentage points at p = {dec(lo):.10f}')
