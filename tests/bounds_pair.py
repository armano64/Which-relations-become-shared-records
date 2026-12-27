"""A short integer proof of the opposite phases of two matched sensors.

No third-party package is needed.  Run with Python 3.10 or later, without -O.
The initial linear system uses outward interval arithmetic. Thereafter every
comparison uses integer masses, integers representing reliabilities and the
Bayes update. The compact supports are bounded below by data processing or
above by explicit simulations. See the calibration section of the paper.
"""
from collections import defaultdict
from fractions import Fraction
from math import isqrt
import json

if not __debug__:
    raise RuntimeError("Run without -O")

S = 1 << 256
D = 10**14
K = 128
T = [0, Fraction(1, 2), Fraction(3, 4), Fraction(3, 2), Fraction(15, 8),
     Fraction(25, 8), None]


class Interval:
    """Endpoints are lo/S and hi/S. Each operation rounds out."""
    def __init__(self, lo, hi):
        assert isinstance(lo, int) and isinstance(hi, int) and lo <= hi
        self.lo = lo
        self.hi = hi

    def __add__(self, other):
        other = enc(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-enc(other))

    def __rsub__(self, other):
        return enc(other) + (-self)

    def __mul__(self, other):
        other = enc(other)
        v = [a*b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Interval(min(v)//S, -(-max(v)//S))

    __rmul__ = __mul__

    def reciprocal(self):
        assert self.lo > 0 or self.hi < 0
        return Interval(S*S//self.hi, -((-S*S)//self.lo))

    def __truediv__(self, other):
        return self * enc(other).reciprocal()

    def __rtruediv__(self, other):
        return enc(other) * self.reciprocal()

    def display(self, digits=16):
        # Return integer bounds in units of 10^(-digits).
        base = 10**digits
        return [self.lo*base//S, -((-self.hi*base)//S)]


def enc(x):
    if isinstance(x, Interval):
        return x
    assert isinstance(x, (int, Fraction))
    u = x*S
    return Interval(u//1, -((-u)//1))


def exp_nonnegative(t):
    assert 0 <= t <= 4
    term = out = enc(1)
    for j in range(1, 129):
        term = term*t/j
        out += term
    # Each subsequent term is at most 4/129 of its predecessor.
    return out + Interval(0, term.hi)


def log_one_plus(x):
    # log(1+x)=2 atanh(x/(2+x)). Only used on 0 <= x <= 1.
    v = x/(2+x)
    assert v.lo >= 0 and 2*v.hi < S
    term = v
    out = enc(0)
    for j in range(100):
        out += term/(2*j+1)
        term = term*v*v
    # Sum of omitted nonnegative terms, with all denominators replaced by 1.
    return 2*(out + Interval(0, 2*term.hi))


def column(t):
    if t is None:
        return list(map(enc, (1, 1, 1, 1, 0, 0)))
    u = exp_nonnegative(t)
    r = (u*u-1)/(u*u+1)
    return [enc(1), r, r*r, r*r*r*r, 2*u/(u*u+1),
            enc(t) + log_one_plus(1/(u*u))-r*t]


def solve():
    columns = [column(t) for t in T]
    matrix = [list(row)+[enc(0)] for row in zip(*columns)]
    matrix.append([enc((1+j) % 2) for j in range(7)]+[enc(1)])
    det = enc(1)
    for j in range(7):
        k = max(range(j, 7), key=lambda i: abs(matrix[i][j].lo + matrix[i][j].hi))
        if j != k:
            matrix[j], matrix[k] = matrix[k], matrix[j]
            det = -det
        pivot = matrix[j][j]
        det *= pivot
        matrix[j] = [x/pivot for x in matrix[j]]
        for i in range(7):
            if i != j:
                t = matrix[i][j]
                matrix[i] = [x-t*y for x, y in zip(matrix[i], matrix[j])]
    coef = [row[-1] for row in matrix]
    assert -3133*S < det.lo*10**8 <= det.hi*10**8 < -3132*S
    assert all((x*((-1)**j)).lo > 0 for j, x in enumerate(coef))
    return columns, coef, det


def initial(columns, coef, side, upper):
    dist = defaultdict(int)
    features = [enc(0) for _ in range(6)]
    for j, col in enumerate(columns):
        p = enc(Fraction(303, 1600) if j == 0 else Fraction(97, 1600) if j == 6 else 0)
        if j % 2 == side:
            p += coef[j]*((-1)**side)*3/4
        assert p.lo >= 0
        features = [a+p*x for a, x in zip(features, col)]
        # Round each mass down. Move any unallocated mass to the extreme.
        r = col[1]
        a = min(D, -((-r.hi*D)//S)) if upper else max(0, r.lo*D//S)
        dist[a] += p.lo*D//S
    assert sum(dist.values()) <= D
    assert features[0].lo <= S <= features[0].hi
    dist[D if upper else 0] += D-sum(dist.values())
    display = [(1+features[1])/2, *features[2:5], 1-features[5]/log_one_plus(enc(1))]
    return {a:p for a, p in dist.items() if p}, [x.display() for x in display]


def combine(dist, upper, parallel):
    """Series or parallel composition of two identical experiments.

    Each input term has probability p/D and magnitude u/D. Accumulate
    exact probability times a common denominator and its first moment.
    The uniform bin coordinate is 1-sqrt(1-x); no roots are approximated.
    """
    assert sum(dist.values()) == D
    assert all(0 <= u <= D and 0 < p <= D for u,p in dist.items())
    masses, first = [0]*K, [0]*K
    sq = K*K

    def add(den, num, base):
        assert 0 <= num <= den
        if not den:
            return
        h = K-1-(isqrt(((den-num)*sq-1)//den) if num < den else 0)
        masses[h] += base*den
        first[h] += base*num

    li = list(dist.items())
    R = D*D
    for j, (u, p) in enumerate(li):
        for k in range(j+1):
            v, q = li[k]
            c = p*q*(1+(j != k))
            if parallel:
                add(R+u*v, D*(u+v), c)
                add(R-u*v, D*abs(u-v), c)
            else:
                add(R, u*v, c)
    total = R*R*(1+parallel)
    assert sum(masses) == total
    out = defaultdict(int)
    for h, t in enumerate(masses):
        if not t:
            continue
        a = first[h]
        left = sq-(K-h)**2
        right = sq-(K-h-1)**2
        assert t*left <= a*sq <= t*right
        if upper:
            # More informative: spread to the two endpoints of the bin.
            out[(left*D+sq-1)//sq] += D*(t*right-a*sq)//(total*(right-left))
            out[(right*D+sq-1)//sq] += D*(a*sq-t*left)//(total*(right-left))
        else:
            # Less informative: forget everything inside the bin.
            out[D*a//t] += D*t//total
    assert sum(out.values()) <= D
    out[D if upper else 0] += D-sum(out.values())
    return {x:w for x, w in out.items() if w}


def verify():
    cols, coef, det = solve()
    banks, values, bounds = [], [], []
    for side, upper, height in [(0, False, 19), (1, True, 16)]:
        current, f = initial(cols, coef, side, upper)
        banks.append(sorted(current.items()))
        values.append(f)
        for _ in range(height):
            current = combine(combine(current, upper, False), upper, True)
        num = sum(x*x*p for x, p in current.items())
        if upper:
            assert 100*num < 60*D**3
        else:
            assert 100*num > 87*D**3
        bounds.append(dict(height=height, upper=upper, numerator=str(num),
                           denominator=str(D**3)))
    assert values[0] == values[1]
    return dict(det_in_1e_neg16=det.display(), coefficients_in_1e_neg16=[v.display() for v in coef],
                observables_in_1e_neg16=values[0], D=D, K=K, starts=banks, phase_bounds=bounds)


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
