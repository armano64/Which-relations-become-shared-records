"""Check the triple construction and the equality score on exact matrices."""
import itertools
from fractions import Fraction as F
from math import prod
import json
import numpy as np

if not __debug__:
    raise RuntimeError("Run without -O")


def check(n):
    dim=4**n
    eye=np.eye(dim,dtype=np.int64)
    zero=0*eye
    X=np.array([[0,1],[1,0]])
    Z=np.diag([1,-1])
    # Matrices stored as 4 times the projection.
    proj={}
    obs={}
    ctx=[]
    def at(m,i):
        return np.kron(np.kron(np.eye(2**i,dtype=np.int64),m),
                       np.eye(2**(2*n-i-1),dtype=np.int64))
    def add(labels,w=F(1)):
        assert len(set(labels))==len(labels)==3
        assert np.array_equal(sum(proj[x] for x in labels),4*eye)
        for x,y in itertools.combinations(labels,2):
            assert not (proj[x]@proj[y]).any()
        ctx.append((labels,w))

    def constraint(key,vs,target,weight):
        assignments=[]
        for signs in itertools.product([1,-1],repeat=len(vs)):
            if target and prod(signs)!=target:
                continue
            p=4*eye
            for v,s in zip(vs,signs):
                p=p@(eye+s*obs[v])
            assert not (p%(2**len(vs))).any()
            proj[key,signs]=p//(2**len(vs))
            assignments.append(signs)
        assert len(assignments)==4
        for i,v in enumerate(vs):
            for s in [1,-1]:
                add([(v,-s)]+[(key,u) for u in assignments if u[i]==s],weight)

    for k in range(n):
        A,B,D,E=at(Z,2*k),at(Z,2*k+1),at(X,2*k+1),at(X,2*k)
        tab=[A,B,A@B,D,E,D@E,A@D,B@E,A@D@B@E]
        for i,v in enumerate(tab):
            name=(k,i)
            obs[name]=v
            for j,value in [('z',zero),('y',zero),('a',4*eye),('b',zero),
                            ('c',4*eye), (1,2*(eye+v)),(-1,2*(eye-v))]:
                proj[name,j]=value
            for block in ['zab','yab','zyc',('z',1,-1)]:
                add([(name,j) for j in block])
        for l,row in enumerate([[0,1,2],[3,4,5],[6,7,8],[0,3,6],[1,4,7],[2,5,8]]):
            constraint(('line',k,l),[(k,j) for j in row],-1 if l==5 else 1,F(1))
    for k,l in itertools.combinations(range(n),2):
        for i,j in itertools.product([0,1,3,4],repeat=2):
            constraint(('pair',k,l,i,j),[(k,i),(l,j)],0,F(1,n))
    for mat in proj.values():
        assert np.array_equal(mat,mat.T)
        assert np.array_equal(mat@mat,4*mat)
    Zsum=3*sum(w for c,w in ctx)
    assert len(ctx)==72*n+32*n*(n-1) and Zsum<=312*n
    score=0
    for x,p in proj.items():
        weights=[w for c,w in ctx if x in c]
        d=sum(weights)
        assert 0<d<=7
        # Born probabilities for P_x and its transpose on the two sides.
        both=F(int(np.trace(p@p)),16*dim)
        score+=sum(a*b*both/(d*Zsum) for a,b in itertools.product(weights,repeat=2))
    assert score==F(1,3)
    return dict(squares=n,dimension=dim,contexts=len(ctx),Z=int(Zsum),
                labels=len(proj),joint_success=str(score))


def scalar():
    # For each observable the auxiliary labels enforce complementary bits.
    vals=[]
    for z,y,a,b,c,p,m in itertools.product(range(2),repeat=7):
        if z+a+b==y+a+b==z+y+c==z+p+m==1:
            vals.append((z,y,p,m))
    assert set(vals)=={(0,0,1,0),(0,0,0,1)}
    # The six required signs cannot be the six products of a scalar square.
    for x in itertools.product([1,-1],repeat=9):
        actual=[prod(x[j:j+3]) for j in range(0,9,3)]+[prod(x[j::3]) for j in range(3)]
        assert actual!=[1,1,1,1,1,-1]
    return "no scalar square"


if __name__=='__main__':
    print(json.dumps(dict(actual=[check(n) for n in [1,2,3]],scalar=scalar()),indent=2))
