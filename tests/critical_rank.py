"""Check the expansion that determines rank switching.

The Gaussian polynomial identities are exact. The independent comparisons
of neighboring ranks and perturbed tests are numerical stress tests only.
"""
from itertools import product
from math import pi, sqrt
import json
import numpy as np
import sympy as sp
from scipy.special import gammaincinv, gammainc
from scipy.optimize import brentq
from numpy.polynomial.legendre import leggauss
from prediction import mixture

if not __debug__:
    raise RuntimeError("Run without -O")


def algebra():
    U,V,y,t,a,m=sp.symbols('U V y t a m',real=True)
    P=(U**2-V**2)/4
    D=1-2*a*U+4*(1-y)*a*a*P
    # m denotes mu/c_G. Expand from the exact tilted density, not
    # from the displayed averaged coefficients.
    raw=-U/(2*a)-(1+1/(4*a*a))*sp.log(D)+2*a*U/3
    vals=sp.series(raw,a,0,3).removeO().expand()
    assert sp.expand(vals.coeff(a,0)-U**2/2+(1-y)*P)==0
    A=vals.coeff(a,1)
    B=vals.coeff(a,2)

    def average(poly):
        return sp.factor(sum(q*sp.factorial2(i-1)*sp.factorial2(j-1)*
                    (-2/(1+y))**(i//2)*(-2/(1-y))**(j//2)
                    for (i,j),q in sp.Poly(poly,U,V).terms()
                    if i%2==0 and j%2==0))
    c=average(a*a*B+(a*A+m*U)**2/2)
    assert sp.simplify(c+2*a*a*(8*y*y-17*y+5)/(9*(1+y)**3)
                         -4*a*m*(2*y-1)/(3*(1+y)**2)+m*m/(1+y))==0
    target=-t*(1-t*t)*((3*t*t+2)*a*a/9+2*a*m/3)-(1-t)*m*m
    assert sp.factor(sp.diff(target,t)+2*c.subs(y,(1-t*t)/(1+t*t))/(1+t*t))==0
    assert target.subs(t,1)==0
    return str(target)


def radial(k,rho):
    sh,w=mixture(k,rho)
    def f(u):
        c=(1+u)/2
        cut=gammaincinv(k/2,c)/(1-rho**2)
        a=gammainc(sh,cut)
        assert abs(w@a-c)<3e-12
        return 4*w@((a-c)**2)
    return f


def neighbor(j,rho):
    c=sqrt(2/pi)*(2+3*(1-rho*rho)/(1+rho*rho))/3
    f,g=radial(j,rho),radial(j+1,rho)
    a,b=1/sqrt(2*j),1/sqrt(2*(j+1))
    x=brentq(lambda u:f(u)-g(u),0,c*1.5*a)
    assert f(.98*x)<g(.98*x) and f(1.02*x)>g(1.02*x)
    ratio=2*x/(a+b)
    assert abs(ratio-c)<.8/j
    return dict(rank=j,rho=rho,bias=x,normalized=ratio,limit=c)


def perturbed(count, last, rho, bias, nodes):
    """Quadratic with count equal weights, one additional scaled weight.

    Invert its characteristic function twice to evaluate the probability
    of simultaneous membership at a prescribed marginal frequency.
    """
    t,w=leggauss(nodes)
    t=np.tan(pi*(t+1)/4)
    w=w*(1+t*t)*pi/4/t
    a=1/sqrt(2*(count+last**2))
    groups=((count,a),(1,a*last))
    log=sum(n*(-1j*s*t-.5*np.log(1-2j*s*t)) for n,s in groups)
    def mean(m):
        return 2/pi*w@np.imag(np.exp(log-1j*m*t))
    m=brentq(lambda x:mean(x)+bias,-1.5,1.5)
    def joint(u):
        ell=-1j*m*(t+u)
        for n,s in groups:
            d=(1-2j*t*s)*(1-2j*u*s)+4*rho**2*t*u*s**2
            ell=ell+n*(-1j*s*(t+u)-.5*np.log(d))
        return np.exp(ell).real
    return 2/pi**2*w@(joint(-t[:,None])-joint(t[:,None]))@w-bias**2


def perturbations():
    out=[]
    for n,rho in product([32,64],[.16,.42]):
        u=neighbor(n,rho)['bias']
        for b in [0.,u,1.1*u]:
            lo=radial(n,rho)(b)
            hi=radial(n+1,rho)(b)
            for x in [-.3,0.,.03,.1,.45,.85,.97,1.,1.05]:
                q=perturbed(n,x,rho,b,220)
                v=perturbed(n,x,rho,b,300)
                assert abs(v-q)<3e-11
                if x==0. or x==1.:
                    assert abs(v-(lo if x==0. else hi))<3e-11
                else:
                    assert v<max(lo,hi)
                    out.append((n,rho,b,x,max(lo,hi)-v))
    return dict(tests=len(out),smallest_gap=min(out,key=lambda row:row[-1]))


if __name__=="__main__":
    rows=[]
    for rho in [.09,.25,.51,.75,.91]:
        a=[neighbor(j,rho) for j in [8,16,32,64,128,256,512,1024]]
        assert all(x['bias']>y['bias'] for x,y in zip(a,a[1:]))
        rows.extend(a)
    print(json.dumps(dict(symbolic=algebra(),switches=rows,
                          perturbations=perturbations()),indent=2))
