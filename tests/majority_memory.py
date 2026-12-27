"""Exact finite tests for the memory of a majority of disjoint pair products.

The direct calculation uses the distribution of the plus count after a
single simultaneous update with arbitrary jumps. The independent
calculation uses the exact Fourier spectrum. All assertions use integers or
rational numbers. Rounding occurs only in the report.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import comb, pi, acos, sqrt, prod, log2, isqrt
from itertools import product
import json

if not __debug__:
    raise RuntimeError("Run without -O")


@lru_cache(None)
def spectrum(n):
    # The majority of n=2m+1 independent edge products. Degree l on the
    # products means degree 2l on the original independent vertex signs.
    assert n>=1 and n%2
    m=n//2
    central=[1]
    for r in range(1,m+1):
        central.append(central[-1]*(4*r-2)//r)
    den=1 << (2*(n-1))
    vals=[]
    for r in range(m+1):
        q,rem=divmod(n*central[m]*central[r]*central[m-r],2*r+1)
        assert not rem and q>0
        vals.append(q)
    assert sum(vals)==den
    return vals,den


def autocorrelation(n, flip, lag=1):
    votes,den=spectrum(n)
    v=(1-2*flip)**(2*lag)
    # Evaluate the generating polynomial with integer Horner steps.
    a,b=v.numerator,v.denominator
    a2,b2=a*a,b*b
    acc=0
    mult=1
    for w in votes[::-1]:
        acc=acc*a2+mult*w
        mult*=b2
    return F(a*acc,den*b**n)


def direct_spectrum(n):
    out=[0]*n
    vals=[1 if 2*x.bit_count()>n else -1 for x in range(1<<n)]
    for mask in range(1<<n):
        s=sum(y*(-1)**((x&mask).bit_count()) for x,y in enumerate(vals))
        if mask.bit_count()%2:
            out[mask.bit_count()-1]+=s*s
        else:
            assert s==0
    w,den=spectrum(n)
    assert all(F(v,1<<(2*n))==F(z,den) for v,z in zip(out[::2],w,strict=True))


def transition(n, flip):
    # Conditional law of the new count given how many votes are now +.
    # Each product flips when exactly one of its two factors flips.
    q=2*flip*(1-flip)
    rows=[]
    for a in range(n+1):
        r=[F(0)]*(n+1)
        for lost in range(a+1):
            for gained in range(n-a+1):
                r[a-lost+gained]+=comb(a,lost)*comb(n-a,gained)*q**(lost+gained)*(1-q)**(n-lost-gained)
        assert sum(r)==1
        rows.append(r)
    return rows


def direct(n, flip):
    mat=transition(n,flip)
    prior=[F(comb(n,i),2**n) for i in range(n+1)]
    assert all(prior[i]*mat[i][j]==prior[j]*mat[j][i] for i,j in product(range(n+1),repeat=2))

    def forward(dist):
        return [sum(p*row[j] for p,row in zip(dist,mat,strict=True)) for j in range(n+1)]

    def positive(dist):
        return [x if 2*j>n else F(0) for j,x in enumerate(dist)]

    base=positive(prior)
    cur=base
    for lag in range(1,8):
        cur=forward(cur)
        assert 4*sum(positive(cur))-1==autocorrelation(n,flip,lag)
    # Memory test with k intervening positive votes.
    # m(l) is the probability of l consecutive positive answers.
    m=[F(1),sum(base)]
    for _ in range(7):
        base=positive(forward(base))
        m.append(sum(base))
    gaps=[m[k+2]-m[k+1]**2/m[k] for k in range(1,7)]
    assert all(d>0 if n>1 else d==0 for d in gaps)
    assert gaps[0]==(autocorrelation(n,flip,2)-autocorrelation(n,flip)**2)/8
    return gaps


def rank_gap(n, flip):
    # The lags between {-1,0} and {1,2} give a Hankel minor.
    a,b,c=[(1+autocorrelation(n,flip,k))/4 for k in (1,2,3)]
    assert a*c-b*b>0
    # The larger matrix with one column per nonzero degree (plus degree 0)
    # has determinant given explicitly by the squared Vandermonde formula.
    w,den=spectrum(n)
    nodes=[F(1)]+[(1-2*flip)**(2*(2*r+1)) for r in range(len(w))]
    weights=[F(1,4)]+[F(v,4*den) for v in w]
    size=len(nodes)
    det=prod(w*z for z,w in zip(nodes,weights,strict=True))
    det*=prod((nodes[i]-nodes[j])**2 for i in range(size) for j in range(i))
    assert det>0
    m=[[F(1+autocorrelation(n,flip,i+j+1),4) for i in range(size)] for j in range(size)]
    check=F(1)
    for i in range(size):
        assert m[i][i]
        check*=m[i][i]
        for j in range(i+1,size):
            r=m[j][i]/m[i][i]
            for k in range(i,size):
                m[j][k]-=r*m[i][k]
    assert det==check
    return size



def full_rank_test(n, mat):
    # Conditional expectations of actual observed products, with no
    # polynomial or character expansion.
    vec = [1 if 2*j>n else -1 for j in range(n+1)]
    val = vec[:]
    basis = []
    for _ in range(n//2+1):
        basis.extend([val,[u*v for u,v in zip(val,vec,strict=True)]])
        val = [sum(x*y for x,y in zip(row,val,strict=True)) for row in mat]
    prior = [F(comb(n,i),2**n) for i in range(n+1)]
    prev = [[sum(x*y*p for x,y,p in zip(c,row,prior,strict=True))
             for c in zip(*mat)] for row in basis]
    cross = [[sum(x*y for x,y in zip(r,q,strict=True)) for q in basis] for r in prev]
    assert cross == [list(r) for r in zip(*cross)]
    for j in range(n+1):
        assert cross[j][j]>0
        for i in range(j+1,n+1):
            ratio=cross[i][j]/cross[j][j]
            for k in range(j,n+1):
                cross[i][k]-=ratio*cross[j][k]
    return len(cross)


def dyadic(n, c, j):
    # Exact floor of 2^j (c-n/2)/sqrt(n).
    t=(2*c-n)*(1<<j)
    u=isqrt(t*t//(4*n))
    return u if t>=0 else -u-(t*t!=4*n*u*u)


def count_generator(n, mat):
    zero=[F(0)]*(n+1)
    j=0
    state={}
    reconstructed=[zero[:] for _ in range(n+1)]
    cond=[{} for _ in range(n+1)]
    prev={0:zero}
    prior=[F(comb(n,i),2**n) for i in range(n+1)]
    while True:
        bins={}
        for c in range(n+1):
            bins.setdefault(dyadic(n,c,j),[]).append(c)
        new={}
        for key,indices in bins.items():
            new[key]=list(map(min,zip(*(mat[c] for c in indices))))
            up=prev[key//2 if j else 0]
            inc=[x-y for x,y in zip(new[key],up,strict=True)]
            assert min(inc)>=0
            weight=sum(inc)
            if weight:
                row=[x/weight for x in inc]
                assert sum(row)==1
                name=(j,key)
                state[name]=(weight*sum(prior[c] for c in indices),row)
                for c in indices:
                    cond[c][name]=weight
                    reconstructed[c]=[x+weight*z for x,z in zip(reconstructed[c],row,strict=True)]
        if len(bins)==n+1:
            break
        prev=new
        j+=1
    assert reconstructed==mat and all(sum(v.values())==1 for v in cond)
    assert sum(m for m,_ in state.values())==1
    # Test the generation step as a stationary hidden-state machine.
    count=[sum(m*row[c] for m,row in state.values()) for c in range(n+1)]
    assert count==prior
    assert all(sum(cond[c].get(name,0)*p for c,p in enumerate(count))==m
               for name,(m,_) in state.items())
    return dict(distinct_bins=len(state),reconstructs_every_row=True,
                entropy_bits_for_display=-sum(float(p)*log2(float(p)) for p,_ in state.values()))



if __name__ == "__main__":
    for n in (1,3,5,7,9):
        direct_spectrum(n)
    report={}
    for n in (1,3,7,15):
        p=F(1,10)
        d=direct(n,p)
        mat=transition(n,p)
        report[n]={"single_event_minor_rank":rank_gap(n,p),
                   "full_rank":full_rank_test(n,mat),
                   "generator":count_generator(n,mat),
                   "violations_plus_block":[str(g) for g in d[:2]],
                   "gaps_for_display":[float(g) for g in d]}
    by_noise=[]
    for denominator in (20,100,500,1000,5000,10000):
        p=F(1,denominator)
        vals={}
        for n in (15,127,1023,4095):
            val=(1-autocorrelation(n,p))/2
            assert 0<val<F(1,2)
            vals[n]=float(val)/sqrt(float(p))
        by_noise.append(dict(flip=str(p),finite_majority_scaled=vals,
                             limiting_majority_scaled=acos(float((1-2*p)**2))/(pi*sqrt(float(p)))))
    print(json.dumps({"memory":report,"probability_of_change_over_sqrt_p":by_noise},indent=2))
