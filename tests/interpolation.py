"""Verify the degree-two interpolation algebra in the Gaussian argument.

For polynomial tests the integration-by-parts consequence can be checked
by direct evaluation of independent mixed normal moments. We also check
the rational test and its planar normalization symbolically.
"""
from functools import lru_cache
import json
import sympy as sp

if not __debug__:
    raise RuntimeError('Run with assertions enabled.')

r = sp.Symbol('r', real=True)


@lru_cache(None)
def moment(a, b, w):
    # E[Z^a conjugate(Z)^b] by pairings. E[Z^2]=r^w and E[Z conjugate(Z)]=1.
    if (a + b) % 2:
        return 0
    if not a:
        return sp.factorial2(b-1)*r**(w*(b//2))
    ans = (a-1)*r**w*moment(a-2, b, w) if a > 1 else 0
    return ans + b*moment(a-1, b-1, w) if b else ans


def polynomial_case(lam, power):
    assert 2*sum(c*c for c in lam) == 1
    n = len(lam)
    x, y = sp.symbols(f'x0:{n+1}'), sp.symbols(f'y0:{n+1}')
    def terms(z, unit):
        q = sum(c*(z[i]**2-r) for i, c in enumerate(lam, 1))
        d = sum(4*c*c*(z[i]**2-r) for i, c in enumerate(lam, 1))
        return q+unit*z[0], d
    s, d = terms(x, sp.I)
    conjugate, dc = terms(y, -sp.I)

    def average(poly):
        out = 0
        for powers, coeff in poly.terms():
            out += coeff*sp.prod(moment(powers[i], powers[n+1+i], 2 if i == 0 else 1)
                                 for i in range(n+1))
        return sp.expand(out)
    def form(v):
        return sp.Poly(v, *x, *y)
    common = form(d)*(form(s)*form(conjugate))**power
    left = sp.diff(r*average(common * form(conjugate)**2), r)
    right = (power+1)*(power+2)*r*average(common * form(dc))
    assert sp.expand(left-right) == 0 and left != 0
    return dict(coefficients=list(map(str, lam)), power=power, derivative=str(left))


def regularization():
    s, z = sp.symbols('s sbar')
    eta, t = sp.symbols('eta t', positive=True)
    U = z*z/(eta+s*z)
    assert sp.cancel(2*U+s*sp.diff(U,s)-z*sp.diff(U,z)) == 0
    assert sp.cancel(sp.diff(U,z,2)-2*eta**2/(s*z+eta)**3) == 0
    # Planar measure in the squared radial coordinate is pi times dt.
    assert sp.integrate(2*eta**2/(t+eta)**3, (t,0,sp.oo)) == 1
    J = sp.sqrt(sp.pi/2)*sp.exp(t**2/2)*sp.erfc(t/sp.sqrt(2))
    assert sp.simplify(sp.diff(J,t) - (t*J-1)) == 0
    antiderivative = t+2*(J-J.subs(t,0))
    a = 2*t*J-1
    assert sp.simplify(sp.diff(antiderivative,t)-a) == 0
    assert sp.simplify(t*antiderivative - a - (t**2+1-sp.sqrt(2*sp.pi)*t)) == 0
    return 'test function, mass and endpoint identities agree'


if __name__ == '__main__':
    q = sp.Rational
    cases = [(q(1,2), -q(1,2)), (q(7,10), q(1,10)), (q(2,3), q(1,6), -q(1,6))]
    data = [polynomial_case(lam, k) for lam in cases for k in range(3)]
    print(json.dumps(dict(polynomials=data, regularization=regularization()), indent=2))
