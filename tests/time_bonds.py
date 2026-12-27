"""Independent checks on the cylinder used in the weak-signal theorem.

1. Enumerate full hidden trajectories on a small graph and convolve with
   BSC noise by an integer Hadamard transform to compute the projections.
2. Compute the joint law of all surviving open-path equivalence classes
   among boundary points, keeping every time, by exact gluing.
3. Cross-check against an exhaustive bond-mask calculation with no gluing.
4. Compute return probabilities, the coarse-walk bound and the extra reach
   of paths allowed to double back in time, by rational arithmetic.

All probability calculations use integers or Fraction. Decimals are for
display. No estimates of asymptotic rates are inferred from these tests.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod
import json

if not __debug__:
    raise RuntimeError("Run without -O")


def chain_graph(a,b):
    v,edges = 2,[]
    for _ in range(b):
        chain=[0]+list(range(v,v+a-1))+[1]
        edges.extend(zip(chain,chain[1:]))
        v+=a-1
    return v,edges


def fwht(a):
    j=1
    while j<len(a):
        for s in range(0,len(a),j*2):
            for i in range(s,s+j):
                a[i],a[i+j]=a[i]+a[i+j],a[i]-a[i+j]
        j*=2


def projections(T,rho,w):
    n,edges=chain_graph(2,2)
    k=T*len(edges)
    noise=[(rho.denominator-rho.numerator)**v.bit_count() *
           (rho.denominator+rho.numerator)**(k-v.bit_count())
           for v in range(1<<k)]
    fwht(noise)
    p=[0]*(1<<k)
    moments=[[0]*(1<<k) for _ in range(1<<n)]
    # Signs are represented by 0 for positive and 1 for negative.
    for bits in range(1<<(T*n)):
        out=0
        for t in range(T):
            state=bits>>(n*t)
            for u,v in edges:
                out=(out<<1)|(((state>>u)^(state>>v))&1)
        m=((bits ^ (bits>>n))&((1<<(n*(T-1)))-1)).bit_count()
        wt=(w.denominator-w.numerator)**m * (
            w.denominator+w.numerator)**(n*(T-1)-m)
        p[out]+=wt
        for S,arr in enumerate(moments):
            arr[out]+=(-1)**((bits&S).bit_count())*wt
    def convolve(a):
        fwht(a)
        a=[x*y for x,y in zip(a,noise)]
        fwht(a)
        return a
    p=convolve(p)
    den=sum(p)
    assert den==(1<<k)*(1<<n)*(2*w.denominator)**(n*(T-1))*(2*rho.denominator)**k
    assert min(p)>0
    ans=[]
    for S,arr in enumerate(moments):
        cnt=Counter((x*x,y) for x,y in zip(convolve(arr),p))
        q=sum(m*F(x,y) for (x,y),m in cnt.items())/den
        assert 0<=q<=1 and (S.bit_count()%2==0 or q==0)
        ans.append(q)
    return ans


def canonical(z):
    used={}
    return tuple(used.setdefault(x,len(used)) for x in z)


@lru_cache(maxsize=500000)
def glue(left,right,offset,keep):
    # Place "left" at coordinate 0 and "right" at offset. Close their
    # equivalence relations transitively, then forget all but "keep".
    parts=list(left)+list(range(len(left),max(len(left),len(right)+offset)))
    first={}
    for i,c in enumerate(right,offset):
        k=first.setdefault(c,i)
        if k!=i and parts[i]!=parts[k]:
            before,after=parts[i],parts[k]
            parts=[after if x==before else x for x in parts]
    return canonical(parts[i] for i in keep)


def join(left,right,offset=0,keep=None):
    if keep is None:
        keep=tuple(range(len(next(iter(left)))))
    c=Counter()
    for i,x in left.items():
        for j,y in right.items():
            c[glue(i,j,offset,keep)]+=x*y
    assert sum(c.values())==sum(left.values())*sum(right.values())
    return c


def repeated(graph,n):
    out=graph
    for _ in range(1,n):
        out=join(out,graph)
    return out


def independent(n,edges,p):
    d={tuple(range(n)):1}
    for x,y in edges:
        c=Counter()
        for state,w in d.items():
            c[state]+=(p.denominator-p.numerator)*w
            merged=canonical(state[x] if z==state[y] else z for z in state)
            c[merged]+=p.numerator*w
        d=c
    return d


def sums(graph,T,offset):
    den=sum(graph.values())
    return [F(sum(w*sum(z[i]==z[j] for j in range(offset,offset+T))
                  for z,w in graph.items()),den) for i in range(T)]


def exact_cells(T,a,b,p,w,m):
    v=independent(T,[(j,j+1) for j in range(T-1)],w)
    h=independent(2*T,[(j,j+T) for j in range(T)],p)
    arm={tuple(range(T)):1}
    leave=tuple(range(T))+tuple(range(2*T,3*T))
    ret=[]
    for depth in range(m+1):
        full=join(join(h,v),v,T)
        star=join(repeated(arm,b),v)
        ret.append((full,max(sums(full,T,T)),max(sums(star,T,0))))
        if depth==m: break
        # Internal junctions carry exactly one independent vertical line.
        branch=h
        for i in range(a-1):
            branch=join(branch,v,T)
            if i==a-2:
                small=join(branch,arm,T,tuple(range(T)))
            branch=join(branch,h,T,leave)
        h=repeated(branch,b)
        arm=repeated(small,b)
    return ret


def direct_masks(T,a,b,p,w):
    # Explicit enumeration is independent of the partition recurrence.
    # Vertex-major order makes the first 2T points the boundary.
    n,edges=chain_graph(a,b)
    bonds=[(u*T+j,v*T+j,p) for u,v in edges for j in range(T)]
    bonds.extend((u*T+j,u*T+j+1,w) for u in range(n) for j in range(T-1))
    assert len(bonds)<=20
    counts=Counter()
    def visit(z,k,weight):
        if k==len(bonds):
            counts[canonical(z[:2*T])]+=weight
            return
        u,v,x=bonds[k]
        visit(z,k+1,weight*(x.denominator-x.numerator))
        if z[u]!=z[v]:
            old=z[v]
            z=[z[u] if t==old else t for t in z]
        visit(z,k+1,weight*x.numerator)
    visit(list(range(T*n)),0,1)
    assert sum(counts.values())==prod(r.denominator for _,_,r in bonds)
    return counts


def event(graph,i,j):
    return F(sum(w for z,w in graph.items() if z[i]==z[j]),sum(graph.values()))


def run():
    rho,w=F(1,4),F(3,4)
    p=rho*rho
    out={}
    for T in (1,2,3):
        q=projections(T,rho,w)
        masks=direct_masks(T,2,2,p,w)
        glued=exact_cells(T,2,2,p,w,1)[1][0]
        assert glued==masks
        b=event(masks,0,T)
        # The optional stronger bound replaces the temporal channel by
        # an erasure using gauge covariance of its sign outcomes.
        sharp=event(exact_cells(T,2,2,p,w*w,1)[1][0],0,T)
        assert q[3] <= sharp <= b
        out["square_T"+str(T)]=dict(
            first_P_projection=float(q[3]),bond_connection=float(b),
            squared_vertical_bound=float(sharp),open_partition_count=len(masks),
            max_nonconstant_projection=float(max(q[1:])))
    assert out["square_T3"]["first_P_projection"] > out["square_T1"]["first_P_projection"]
    assert out["square_T3"]["bond_connection"] > out["square_T1"]["bond_connection"]
    rows=[]
    for a,b in ((2,2),(3,2),(2,3)):
        for T in (2,3):
            # Weaker signal makes the walk-series bound directly applicable.
            cells=exact_cells(T,a,b,F(1,128),w,4 if T==2 else 2)
            if T==2: assert cells[1][0]==direct_masks(T,a,b,F(1,128),w)
            for j,((_,x,y),(_,next_x,_)) in enumerate(zip(cells,cells[1:])):
                assert b*y*x<=F(1,2)
                upper=2*b**a*y**(a+1)*x**a
                assert 0<next_x<=upper
                rows.append(dict(a=a,b=b,T=T,j=j,X=float(x),Y=float(y),
                                 next_X=float(next_x),walk_bound=float(upper)))
    out["walk_bounds"]=rows
    return out


if __name__=="__main__":
    print(json.dumps(run(),indent=2))
