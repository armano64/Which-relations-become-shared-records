"""Checks on the sharp low-correlation prediction law.

The two microscopic majority formulas use distinct forests of comparisons.
Rational computations of their autocorrelations are checked by direct
enumeration of the hidden signs in the small cases. The Gaussian
calculations cross-check the characteristic-function inversion against
gamma mixtures, and search radial thresholds for possible counterexamples
at larger correlations. These latter tests use floating point, not proof.
"""
from math import acos,asin,pi,sqrt,comb,exp
from fractions import Fraction as F
import json
import numpy as np
from scipy.special import gammainc, betainc, gammaln
from scipy.stats import nbinom
from scipy.optimize import minimize_scalar
from scipy.integrate import quad
from numpy.polynomial.legendre import leggauss
from majority_memory import spectrum, autocorrelation

if not __debug__:
    raise RuntimeError("Run without -O")


def branch(n,z):
    """Majority on (n-1)/2 paths of two edges and one additional edge.

    Every nonempty subset of a two-edge path has two odd vertices.
    Use the derivative of (1+2zt+zt²)^m for integer recurrence.
    """
    vals,den=spectrum(n)
    m=(n-1)//2
    a,b=z.numerator,z.denominator
    coeff=[b**m]   # (b + 2a t + a t²)^m
    for i in range(1,2*m+1):
        v=(2*(m-i+1)*a*coeff[i-1] +
           ((2*m-i+2)*a*coeff[i-2] if i>=2 else 0))
        q,r=divmod(v,b*i)
        assert r==0 and q>=0
        coeff.append(q)
    assert sum(coeff)==(b+3*a)**m
    coeff.append(0)
    result=0
    for j,w in enumerate(vals):
        k=2*j+1
        count,rem=divmod(w,comb(n,k))
        assert rem==0
        result+=count*(coeff[k]*b+coeff[k-1]*a)
    return F(result,den*b**(m+1))


def brute(n,omega,join):
    # Explicit direct Walsh transform on the hidden vertex spins.
    edges=[]
    for i in range((n-1)//2):
        j=i*(3 if join else 4)
        edges.extend([(j,j+1),(j+1 if join else j+2,j+2 if join else j+3)])
    m=(n-1)//2*(3 if join else 4)
    edges.append((m,m+1))
    N=m+2
    f=[]
    for bits in range(1<<N):
        v=sum(1-2*(((bits>>i)^(bits>>j))&1) for i,j in edges)
        f.append(int(v>0)*2-1)
    for k in range(N):
        for i in range(1<<N):
            if not i&(1<<k):
                j=i|(1<<k)
                f[i],f[j]=f[i]+f[j],f[i]-f[j]
    bydeg=[0]*(N+1)
    for i,w in enumerate(f):
        bydeg[i.bit_count()]+=w*w
    assert bydeg[0]==0 and sum(bydeg)==4**N
    return sum(w*omega**i for i,w in enumerate(bydeg))/4**N


def forests():
    results=[]
    for omega in [F(1,5),F(3,4),F(9,10)]:
        for n in [1,3,7,31,127,511,2047]:
            a=autocorrelation(n,(1-omega)/2)
            b=branch(n,omega**2)
            if n<=7:
                assert a==brute(n,omega,False)
                assert b==brute(n,omega,True)
            assert a<b if n>=3 else a==b
            x=2/pi*asin(float(omega**2))
            row=dict(omega=str(omega),votes=n,pairs=float(a),paths=float(b),
                     limit=x)
            results.append(row)
            if n>=2047:
                assert abs(float(a)-x)<1/1000 and abs(float(b)-x)<1/1000
    return results


def mixture(d,rho):
    # If the squared radius has d degrees of freedom, the joint Laplace
    # transform factors into two independent gamma transforms given a
    # negative binomial index. Returned shape and weights parameterize it.
    z=rho**2
    k=np.arange(int(nbinom.ppf(1-1e-14,d/2,1-z))+1)
    w=nbinom.pmf(k,d/2,1-z)
    assert abs(w.sum()-1)<2e-12
    return d/2+k,w/w.sum()


def radial(d,rho):
    sh,w=mixture(d,rho)
    def cov(threshold):
        probs=gammainc(sh,threshold/(2*(1-rho**2)))
        avg=np.dot(probs,w)
        assert abs(avg-gammainc(d/2,threshold/2))<1e-11
        return 4*np.dot((probs-avg)**2,w)
    opt=minimize_scalar(lambda t:-cov(t),bounds=(max(1e-8,d-6*sqrt(2*d)),
                                               d+6*sqrt(2*d)),method="bounded")
    assert opt.success
    return cov(d),opt.x,-opt.fun


def cone(d,rho):
    # Difference of squared norms, d terms each. The event is a beta tail
    # conditional on the two independent negative binomial indices.
    sh,w=mixture(d,rho)
    p=betainc(sh[:,None],sh[None,:],.5)
    assert abs(w@p@w-.5)<1e-12
    return w@(2*p-1)**2@w


def transform(d,rho,difference=False,nodes=180):
    # Integrate the two-variable characteristic function over the real
    # axes after a tangent substitution. Use conjugate symmetry.
    t,w=leggauss(nodes)
    t=np.tan(pi*(t+1)/4)
    u=t[:,None]
    w=w*(1+t*t)*pi/4
    scale=1/sqrt((4 if difference else 2)*d)
    def joint(x,y):
        a=x*scale
        b=y*scale
        w0=(1-2j*a)*(1-2j*b)+4*rho**2*a*b
        # Use a continuous branch of the logarithm, not a complex power
        # of a product with an ambiguous argument.
        v=d*(-1j*(a+b)-np.log(w0)/2)
        return np.exp(2*v.real if difference else v).real
    corr=(2/pi**2)*w@((joint(t,-u)-joint(t,u))/(t*u))@w
    bias=0 if difference else 1-2*gammainc(d/2,d/2)
    return corr-bias*bias


def moment(d):
    # The first absolute moment of (chi²_d - d)/sqrt(2d) is available
    # from a gamma integral. The independent calculation uses a single
    # characteristic function. Here kappa^2=1/(4d).
    exact=4*d*exp((d/2-1)*np.log(d)-d/2-d/2*np.log(2)-gammaln(d/2))/sqrt(2*d)
    def term(t):
        y=t/sqrt(2*d)
        return -np.expm1(d*(-1j*y-.5*np.log(1-2j*y))).real/t**2
    q,_=quad(term,0,100,epsabs=1e-10)
    q=(q+.01)*2/pi
    assert abs(exact-q)<1e-8
    return exact,(sqrt(2/pi)-exact)*4*d


def gaussians():
    rows=[]
    for d in [12,32,64,128,256]:
        m,gap=moment(d)
        for rho in [.05,.16,.31,.5,.8]:
            exact,threshold,best=radial(d,rho)
            other=cone(d,rho)
            # The smallest radial case has a slowly decaying oscillatory
            # tail. Refine that quadrature and independently check convergence.
            v=transform(d,rho,nodes=900 if d==12 else 180)
            if d==12: assert abs(transform(d,rho,nodes=600)-v)<2e-8
            u=transform(d,rho,True)
            assert max(abs(v-exact),abs(u-other))<2e-8
            ref=2/pi*asin(rho**2)
            assert exact<=best+1e-11
            rows.append(dict(d=d,rho=rho,radial=exact,cone=other,
                             radial_max=best,radial_cut=threshold,
                             limit=ref,mean_abs=m,scaled_L1_gap=gap,
                             inversion_error=max(abs(v-exact),abs(u-other))))
    return rows


if __name__=="__main__":
    print(json.dumps(dict(forests=forests(),gaussians=gaussians()),indent=2))
