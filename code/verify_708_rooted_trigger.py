"""Exact small checks for the rooted-half trigger certificate. Standard library only."""
from fractions import Fraction as F
from itertools import combinations
from math import prod

def subsets(B):
    B = tuple(B)
    return [frozenset(c) for k in range(len(B)+1) for c in combinations(B,k)]

def check(x,w,p):
    n=len(x); masks=subsets(range(n)); empty=frozenset()
    cost=lambda B:sum((x[i] for i in B),F(0))
    load=lambda B:sum((w[i] for i in B),F(0))
    U=lambda B:max(F(0),load(B)-1)
    L=lambda B:max(F(0),load(B)-2)
    mon=lambda B:prod((p[i] for i in B),start=F(1))
    feasible=[B for B in masks if cost(B)<=1]
    h={B:F(0) for B in masks}; v=h.copy(); expected=F(0)
    for i in range(n):
        earlier=[D for D in subsets(range(i)) if cost(D)<=(1-x[i])/2]
        knots=sorted({F(0),w[i]}|{min(w[i],max(F(0),load(D)+w[i]-1)) for D in earlier})
        for lo,hi in zip(knots,knots[1:]):
            if lo==hi: continue
            u=(lo+hi)/2; width=hi-lo
            family=[D for D in earlier if load(D)+w[i]>=1+u and all(load(D-{j})+w[i]<1+u for j in D)]
            if not family: continue
            roots=[D|{i} for D in family]
            T=sum(map(mon,roots)); Q=sum(mon(S|R) for S in roots for R in roots)
            alpha=T/Q; expected+=width*T*T/Q
            assert 0<alpha<=1
            for S in roots:
                h[S]+=width*2*alpha
                ell=max(1,(2-load(S))//max(w)+1)
                outside=set(range(n))-S
                opts=[(k,[S|frozenset(C) for C in combinations(sorted(outside),k) if cost(S|frozenset(C))<=1]) for k in {1,ell}]
                _, chosen=min(opts,key=lambda kv:sum(map(mon,kv[1])))
                for E in chosen: v[E]+=width
                for R in roots: h[S|R]-=width*alpha*alpha
    for B in masks:
        hb=sum(h[D] for D in subsets(B)); vb=sum(v[D] for D in subsets(B))
        assert hb<=U(B),(B,hb,U(B))
        if B in feasible:
            assert L(B)<=vb,(B,L(B),vb)
            groups=[set(),set()]
            for i in sorted(B,reverse=True):
                k=min(range(2),key=lambda j:cost(groups[j]));groups[k].add(i)
            for G in groups:
                for D in subsets(G):
                    if D: assert 2*cost(D)-x[max(D)]<=1
    assert h[empty]==v[empty]==0
    assert all(not h[B] and not v[B] for B in masks if B not in feasible)
    assert all(abs(h[B])<=3**len(B) and abs(v[B])<=2**len(B) for B in masks)
    assert sum(h[B]*mon(B) for B in masks)==expected
    print(f'{len(masks)} targets; {len(feasible)} feasible; all exact checks passed')
    print('quadratic mean:',expected,'source majorant:',sum(v[B]*mon(B) for B in masks))

if __name__=='__main__':
    check(list(map(F,['1/20','1/10','3/20','1/5','3/10','9/20'])),list(map(F,['3/4','1/2','4/5','2/5','9/10','3/5'])),[F(1,11+i) for i in range(6)])
    check([F(1,7)]*6,[F(2,5)]*6,[F(1,20)]*6)
    # e<3 and exp(x)<=1/(1-x) for 0<=x<1 give rational bounds.
    assert F(128*3,512)/(1-F(4,512))<1
    assert F(1,64)*(1+F(256,63))<1
    print('uniform comparable-price threshold 1/512: rational bounds passed')
