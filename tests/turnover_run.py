"""Execute the paper's two- and three-time constructions on the actual height-13 graph.

A transversal row indexes one path. At level j, groups of 2^v_2(j) adjacent
rows share a vertex, with the two terminal levels each having one vertex.
Generate consecutive strips of 256 longitudinal steps to bound memory use.
The decoder below receives only signed reports (0 denotes erasure).
The true vertex signs are retained separately for scoring.
"""
from itertools import product
from math import log
import json
import numpy as np
from turnover import ORDERS

if not __debug__:
    raise RuntimeError("Run without -O")

WIDTH = 8192
MODULE = 256
ROUTES = WIDTH//MODULE


def spins(rng,level,times):
    copies = (level & -level) if level else WIDTH
    n = WIDTH // copies
    start = 2*rng.integers(2, size=n, dtype=np.int8)-1
    d = np.where(rng.integers(1000, size=(times-1,n),dtype=np.int16)==0, -1, 1).astype(np.int8)
    vals = np.cumprod(np.vstack((start,d)),axis=0,dtype=np.int8)
    return np.repeat(vals,copies,axis=1)


def series(a,b):
    # Stable combination of two independent full log likelihoods for a
    # product. Signed infinite values stand for perfect observations.
    x, y = np.abs(a), np.abs(b)
    m = np.minimum(x,y)
    diff = np.zeros_like(x)
    np.subtract(x, y, out=diff, where=np.isfinite(m))
    return np.sign(a)*np.sign(b)*(m + np.log1p(np.exp(-x-y)) -
                                  np.log1p(np.exp(-np.abs(diff))))


def parallel(a,b):
    # Opposite certainties cannot occur on a physical input.
    assert not np.any(np.isinf(a) & np.isinf(b) & (np.sign(a)!=np.sign(b)))
    return a+b


def aggregate(L):
    # (times, longitudinal, transverse) matrix of equal-sized cells.
    while L.shape[1]>1:
        seq=series(L[:,0::2,:], L[:,1::2,:])
        L=parallel(seq[:,:,0::2], seq[:,:,1::2])
    assert np.all(~np.isnan(L))
    return L[:,0,:]


def connectivity(matrix):
    # True exactly when a path of revealed links crosses each full module.
    v=matrix
    while v.shape[1]>1:
        v=v[:,::2]&v[:,1::2]
        v=v[:,:,::2]|v[:,:,1::2]
    return v[:,0]


def block(y):
    # Adjacent longitudinal and transverse runs of four form H_2 cells.
    # Width axes after reshaping are cell, branch, arm.
    times=y.shape[0]
    obs=y.reshape(times, MODULE//4, 4, WIDTH//4, 2, 2)
    values = []
    stages = []
    for order in (ORDERS if times==3 else ((0,1),(1,0))):
        anchor=order[0]
        ready=np.zeros((MODULE//4,WIDTH//4), dtype=bool)
        llr=np.zeros(ready.shape)
        count=[0]*(1+times)
        xl=np.zeros(ready.shape+(2,2),dtype=np.int8)
        xr=xl.copy()
        lo_lag=np.zeros_like(xl)
        hi_lag=np.zeros_like(xr)
        for k,lag in enumerate(order):
            # Scan arms at the first time at which their interior link is open.
            # For each branch, keep the earliest successful arm on each side.
            pl=obs[anchor,:,0]*obs[lag,:,1]
            pr=obs[anchor,:,3]*obs[lag,:,2]
            for val,incoming,which in [(xl,pl,lo_lag),(xr,pr,hi_lag)]:
                new=(~np.any(val,axis=-1))[...,None] & (incoming!=0)
                val[new]=incoming[new]
                which[new]=lag
            for j in range(2):
                lft=np.where(xl[:,:,j,0]!=0,0,1)
                rgt=np.where(xr[:,:,j,0]!=0,0,1)
                def take(array,index):
                    return np.where(index==0,array[:,:,j,0],array[:,:,j,1])
                val=take(xl,lft)*take(xr,rgt)
                new=(val!=0) & ~ready
                count[k]+=int(new.sum())
                ready |= new
                a,b=take(lo_lag,lft),take(hi_lag,rgt)
                span=np.maximum(np.maximum(a,b),anchor)-np.minimum(np.minimum(a,b),anchor)
                for h in range(k+1):
                    r=.998**(2*h)
                    strength=np.inf if h==0 else log((1+r)/(1-r))
                    subset=new&(span==h)
                    llr[subset]=val[subset]*strength
        count[times]=int((~ready).sum())
        assert sum(count)==llr.size
        stages.append(count)
        values.append(llr)
    return np.stack(values), np.array(stages)


def run(seed,times=3):
    assert times in (2,3)
    rng=np.random.default_rng(seed)
    left=spins(rng,0,times)
    initial=left[:,0].copy()
    stages=np.zeros((times,times+1),dtype=np.int64)
    connected=[]
    route_answer=np.ones((times,ROUTES),dtype=np.int8)
    stats=dict(interior_certainty_errors=0,module_ties=0,module_errors=0)
    interventions=[]
    for t in range(ROUTES):
        first=left.copy()
        # All physical observations are made from explicitly shared spins.
        obs=np.empty((times,MODULE,WIDTH),dtype=np.int8)
        interior_start=[]
        interior_goal=[]
        for j in range(MODULE):
            right=spins(rng,t*MODULE+j+1,times)
            if j%4==0:
                interior_start.append(left[:,::4])
            if j%4==3:
                interior_goal.append(right[:,::4])
            obs[:,j]=left*right
            left=right
        opened=(rng.integers(5,size=obs.shape,dtype=np.int8)<3)
        obs[~opened]=0
        connected.append(connectivity(opened))
        message,cnt=block(obs)
        stages+=cnt
        # Sign consistency and scoring. These arrays do not enter the decoder.
        cell_truth=np.stack(interior_start,axis=1)*np.stack(interior_goal,axis=1)
        stats["interior_certainty_errors"]+=int(np.sum(np.isinf(message)&(np.sign(message)!=cell_truth)))
        assert np.array_equal(np.isinf(message),connect_cells_4(opened))
        log_odds=aggregate(message)
        assert log_odds.shape == (times,ROUTES)
        truth=first[:,::MODULE]*left[:,::MODULE]
        stats["module_ties"]+=int(np.sum(log_odds==0))
        guesses=np.where(log_odds==0,2*rng.integers(2,size=truth.shape,dtype=np.int8)-1,
                         np.sign(log_odds).astype(np.int8))
        stats["module_errors"]+=int(np.sum(guesses!=truth))
        if t == ROUTES-1:
            # Force all possible terminal trajectories with all other random
            # variables held fixed. Re-run the real decoder on the affected
            # final strip, changing only the incident terminal reports.
            for bits in product((-1,1), repeat=times):
                forced=initial*np.array(bits, dtype=np.int8)
                multiplier=forced*left[:,0]
                edited=obs.copy()
                edited[:,-1]*=multiplier[:,None]
                changed,_=block(edited)
                newval=aggregate(changed)
                assert np.all(newval==log_odds*multiplier[:,None])
                result=np.sign(newval)*route_answer
                interventions.append(dict(target=list(bits), all_correct=bool(np.all(result==np.array(bits)[:,None]))))
        route_answer *= guesses
    final=left[:,0].copy()
    target=initial*final
    overall=connectivity(np.stack(connected,axis=1))
    assert stages.sum()==times*(WIDTH//4)**2
    assert stats["interior_certainty_errors"]==0
    assert np.all(route_answer==target[:,None])
    assert all(test['all_correct'] for test in interventions)
    return dict(seed=seed, times=times, height=13, links_per_snapshot=WIDTH**2,
                physical_vertex_count=2+2*(4**13-1)//3,
                full_snapshot_has_path=overall[:,0].tolist(),
                true_terminal_product=target.tolist(), interventions=interventions,
                correct_readers_by_time=np.sum(route_answer==target[:,None],axis=1).tolist(),
                timewise_stages_then_erasures=stages.tolist(),
                all_correct=bool(np.all(route_answer==target[:,None])), **stats)


def connect_cells_4(bits):
    for _ in range(2):
        s=bits[:,::2]&bits[:,1::2]
        bits=s[:,:,::2]|s[:,:,1::2]
    return bits


if __name__=="__main__":
    import sys
    seeds=[int(v) for v in sys.argv[1:]] or [1013]
    print(json.dumps([run(seed,times) for times in (2,3) for seed in seeds],indent=2))
