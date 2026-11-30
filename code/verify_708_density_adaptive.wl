{
Resolve[ForAll[{c},Implies[0<c<1,1-(1-c^2)/4>(1+(1-c^2)/4)c^2]],Reals],
Resolve[ForAll[{t,b0,d0},Implies[0<t<=b0&&0<d0<=b0,t+d0<=2b0]],Reals],
Resolve[ForAll[{x,d},Implies[0<d<=1&&x>2+d,(1-d/64)x-d/64>2+d/2]],Reals],
Resolve[ForAll[{a,b,p,m},Implies[a>=1&&b>=1&&p>=1&&m>=1&&a^2<=m p&&b^2<=m p,a b<=m p]],Reals]
}
