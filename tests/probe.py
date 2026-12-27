"""Check the identifying instrument at four links using integer odds."""
from itertools import product
import json

if not __debug__:
    raise RuntimeError("Run without -O")


def test():
    # Even parity words of the four-cycle. The partition is deliberately
    # asymmetric in the links and nonconstant.
    n=4
    B=4**n+1
    positions=list(product(range(n),repeat=n))
    words=[x for x in range(1<<n) if x.bit_count()%2==0]
    labels={x:int(x in (0,3,5)) for x in words}

    def atom(order,y,rule):
        # Clear all negative exponents with a common power of B.
        e=[(n+2)**i for i in order]
        return [(x,B**sum(w for i,w in enumerate(e) if ((x^y)>>i)&1==0),
                   rule[x]) for x in words]

    def score(terms):
        return sum(m*t for _,m,t in terms),sum(m for _,m,t in terms)

    num,den=score(atom(range(n),0,labels))
    total=hits=0
    for rule in [labels,{x:int(x in (0,3,12,15)) for x in words}]:
        for order in positions:
            for y in range(16):
                a,b=score(atom(order,y,rule))
                total+=1
                left=(a*den==b*num)
                image={sum((((x^y)>>i)&1)<<j for i,j in enumerate(order)):rule[x]
                       for x in words}
                right=len(set(order))==n and image==labels
                assert left==right
                hits+=int(left)
    assert hits>0
    return dict(outcomes=total,matches=hits,basis=B,word_count=len(words))


if __name__=="__main__":
    print(json.dumps(test(),indent=2))
