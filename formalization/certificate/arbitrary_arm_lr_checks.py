#!/usr/bin/env python3
"""Exact integer DP checks for the separate arbitrary-arm LR route.

The finite checks corroborate, but do not prove, the all-length
recurrence argument in ARBITRARY_ARM_LR_NOTE.md.
"""
import argparse
import functools
import json
import random

def arm(length, hub, first=None):
    """Selected-rank counts for a path arm, with optional hub/first bit."""
    if length == 0:
        return [1]
    states = {(hub,v,v):1 for v in (0,1) if first is None or v == first}
    for _ in range(1,length):
        next_states = {}
        for (u,v,k), count in states.items():
            for w in (0,1):
                if not (u or v or w):
                    continue
                key = (v,w,k+w)
                next_states[key] = next_states.get(key,0)+count
        states = next_states
    coeffs = [0]*(length+1)
    for (u,v,k), count in states.items():
        if u or v:
            coeffs[k] += count
    return coeffs

@functools.lru_cache(None)
def factors(length):
    return arm(length,1),arm(length,0),arm(length,0,0)

def trim(p):
    p=list(p)
    while p and p[-1] == 0:p.pop()
    return p

def add(*ps):
    n=max(map(len,ps))
    return [sum(p[k] if k<len(p) else 0 for p in ps) for k in range(n)]

def shift(p):
    return [0]+p

def lc(p):
    return all(p[i]**2>=p[i-1]*p[i+1] for i in range(1,len(p)-1))

def no_holes(p):
    support=[i for i,v in enumerate(p) if v]
    return not support or len(support)==support[-1]-support[0]+1

def lr(p,q):
    n=max(len(p),len(q))
    p=p+[0]*(n-len(p));q=q+[0]*(n-len(q))
    return all(p[j]*q[i]<=p[i]*q[j] for i in range(n) for j in range(i,n))

def mul(p,q):
    result=[0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        if x:
            for j,y in enumerate(q):
                if y:result[i+j]+=x*y
    return result

@functools.lru_cache(2000)
def spider(arms):
    a=b=c=[1]
    for length in arms:
        x,y,z=factors(length);a=mul(a,x);b=mul(b,y);c=mul(c,z)
    return [u+v-w for u,v,w in zip([0]+a,b+[0],c+[0])]

def mode(p):
    m=max(p);lo=p.index(m);hi=len(p)-1-p[::-1].index(m)
    if any(x>y for x,y in zip(p[:lo],p[1:lo+1])) or any(x<y for x,y in zip(p[lo:],p[lo+1:])):
        return None
    return lo,hi

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--max-length',type=int,default=100)
    parser.add_argument('--spider-samples',type=int,default=1000)
    args=parser.parse_args()
    n=args.max_length
    checks={}
    def check(name,value,detail):
        checks[name]=checks.get(name,0)+1
        if not value:raise AssertionError((name,detail))
    for L in range(n+1):
        a,b,c=factors(L)
        if L>=3:
            check('A recurrence',trim(a)==trim(shift(add(*(factors(L-k)[0] for k in (1,2,3))))),L)
        if L>=2:
            check('B recurrence',trim(b)==trim(shift(add(factors(L-1)[0],factors(L-2)[0]))),L)
            check('C recurrence',trim(c)==trim(shift(factors(L-2)[0])),L)
        for name,p in zip('ABC',(a,b,c)):
            check(name+' LC',lc(p),L)
            check(name+' interval support',no_holes(p),L)
        check('A LR B',lr(a,b),L)
        check('C LR B',lr(c,b),L)
        if L<n:
            for name,p,q in zip('ABC',(a,b,c),factors(L+1)):
                check(name+' lower extension LR',lr(p,q),L)
                check(name+' upper extension LR',lr(q,shift(p)),L)
    rnd=random.Random(20261227)
    for _ in range(args.spider_samples):
        arms=tuple(sorted(rnd.choices(range(1,13),k=rnd.randrange(3,19))))
        m=mode(spider(arms));check('sampled spider unimodality',m is not None,arms)
        for L in set(arms):
            edited=list(arms);edited.remove(L)
            if L>1:edited.append(L-1)
            shortened=tuple(sorted(edited));q=mode(spider(shortened))
            check('sampled spider leaf mode step',
                  q is not None and q[0]<=m[1]+1 and m[0]<=q[1]+1,
                  (arms,shortened,m,q))
    print(json.dumps({'max_arm_length':n,'sampled_spiders':args.spider_samples,'checks':checks,'total':sum(checks.values()),'failures':0},indent=2))
if __name__=='__main__':main()
