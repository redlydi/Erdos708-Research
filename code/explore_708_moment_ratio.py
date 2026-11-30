import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,hstack,vstack
rng=np.random.default_rng(70812)
for n in [6,7,8,11]:
    N=1<<n
    a=np.arange(N)
    bits=((a[:,None]>>np.arange(n))&1)
    sub=((a[:,None]&a)==a)
    done=0
    best=99
    bestdata=None
    for j in range(250 if n<11 else 25):
        c=rng.integers(1,30,n)
        budget=int(rng.integers(30,90))
        c=np.minimum(c,budget)
        w=rng.integers(2,11,n)
        good=bits@c<=budget
        load=bits@w
        ids=a[good]
        L=np.maximum(0,load[good]-20)
        U=np.maximum(0,load-10)
        if max(L)<=0:
            continue
        eq=hstack([csr_matrix(sub[:,ids].T[:,good].astype(float)),
                   -csr_matrix(sub[:,ids].T.astype(float))],format='csr')
        eq=vstack([eq,csr_matrix(np.r_[L,np.zeros(N)][None,:])],format='csr')
        res=linprog(np.r_[np.zeros(len(ids)),U],A_eq=eq,
                    b_eq=np.r_[np.zeros(len(ids)),1],bounds=(0,None),method='highs')
        done+=1
        if res.success and res.fun<best-1e-9:
            best=res.fun
            bestdata=(c,budget,w)
            print('best',n,j,best,c,budget,w,flush=True)
        if res.success and res.fun<1-1e-8:
            print('NUMERICAL CANDIDATE ONLY',n,c,budget,w,res.fun,flush=True)
            print([(int(i),x) for i,x in zip(ids,res.x[:len(ids)]) if x>1e-8])
            print([(int(i),x) for i,x in zip(a,res.x[len(ids):]) if x>1e-8])
            quit()
    print('DONE',n,done,best,bestdata,flush=True)
