{
Resolve[ForAll[{c,a,b},Implies[0<=c&&0<=a&&0<=b,Max[0,a-c]+Max[0,b-c]<=Max[0,a+b-c]]],Reals],
Resolve[ForAll[{s,w,q,eps},Implies[0<=s<1&&0<=q<=1&&0<=eps&&w-q<=1+eps,Max[0,s+w-2]<=Max[0,s+q-1]+eps]],Reals],
Resolve[ForAll[{e,p,N},Implies[e>1&&p>1&&N>0&&e^2 p<N&&e^3>N,p<e&&e^2<N]],Reals],
Resolve[ForAll[{N,e,q},Implies[N>=1&&e>=1&&q>=1&&e^3<=N&&e q^2<=N,N>=e^2 q&&N^2>=e^3 q^3]],Reals]
}
