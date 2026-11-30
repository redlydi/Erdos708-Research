{
Resolve[ForAll[{z,j},Implies[0<=z<=1&&j>=0,Min[z j,1]>=0&&Min[z j,1]<=1]],Reals],
Resolve[ForAll[{x,y},Implies[0<=y<=x&&(x==y||y>=1),Max[0,x-1]-Max[0,y-1]==x-y]],Reals],
Resolve[ForAll[{s,a,b},Implies[0<=s<=1&&a>=0&&b>=0,Max[0,s+a-1]+Max[0,s+b-1]<=Max[0,s+a+b-1]]],Reals],
Resolve[ForAll[{e,p,n},Implies[e>1&&p>1&&n>0&&e^2 p<n&&e^3>n,p<e&&e^2<n]],Reals],
(2/5)(1-1/5)>1/4,
1-8201/10000<1/4
}
