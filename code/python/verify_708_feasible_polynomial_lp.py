from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog

rng=np.random.default_rng(708)
for n in (5,6,8,10):
    passed=0; maximum=0
    for trial in range(25):
        c=rng.integers(1,21,n);w=rng.integers(1,11,n);s=int(rng.integers(0,10))
        a=np.arange(1<<n); mask=(a[:,None]>>np.arange(n))&1
        good=mask@c<=30; load=s+mask@w
        # G = sum on feasible monomials; upper hinge on all, lower excess on feasible.
        ids=a[good]; mat=((a[:,None]&ids)==ids).astype(float)
        hi=np.maximum(0,load-10);lo=np.maximum(0,load[good]-20)
        res=linprog(np.zeros(len(ids)),A_ub=np.vstack([mat,-mat[good]]),b_ub=np.r_[hi,-lo],bounds=(None,None),method='highs')
        if not res.success:
            print('solver failed',n,trial,res.message);continue
        coeff=[Fraction(float(v)).limit_denominator(10**6) for v in res.x]
        den=lcm(*(v.denominator for v in coeff))
        vals=[0]*(1<<n)
        for i,v in zip(ids,coeff): vals[int(i)]=v.numerator*(den//v.denominator)
        for b in range(n):
            for i in range(1<<n):
                if i&(1<<b): vals[i]+=vals[i^(1<<b)]
        ok=all(vals[i]<=int(hi[i])*den and (not good[i] or vals[i]>=max(0,int(load[i])-20)*den) for i in range(1<<n))
        if ok: passed+=1;maximum=max(maximum,max(abs(v) for v in coeff)/10)
        else: print('rational reconstruction failed',n,trial)
    print(n,passed,25,str(maximum),flush=True)
