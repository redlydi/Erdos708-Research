"""Exact rational certificate for beta=351/50 and e0=2717/1000.
No floating-point arithmetic is used in the certified inequality.
"""
from fractions import Fraction
N=2000
S=10**12
BN=14040
EN=5434
L=[0]*(8*N+1)
U=L.copy()
for i in range(1,8*N):
    L[i+1]=L[i]+S//(i+1)
    U[i+1]=U[i]+(-(-S//i))
worst=None
for lo in range(N,BN-2*EN+1):
    hi=lo+1
    ulo=(BN-hi)//2
    uhi=(BN-lo+1)//2
    vhi=BN-lo-EN
    # Twice the lower bound for Dickman rho, in units S^-2.
    bd=2*S*(S-U[uhi]+U[N])
    for i in range(N,ulo-N):
        jend=ulo-i-1
        if jend>N:
            bd+=(L[i+1]-L[i])*(L[jend]-L[N])
    # Subtract twice the upper bound on the compatible E-pair mass.
    for i in range(N,hi):
        jend=min(hi,vhi-i+1)
        if jend>N:
            bd-=(U[i+1]-U[i])*(U[jend]-U[N])
    # Third-order Bonferroni correction for rho when u0>3.
    ex=max(0,uhi-3*N)
    bd-= -(-(S*S*ex**3)//(18*N**3))
    worst=bd if worst is None else min(worst,bd)
assert worst>2*S*S//2000
print('Exact certified lower bound:', Fraction(worst,2*S*S))
print('Decimal (display only):',float(Fraction(worst,2*S*S)))
