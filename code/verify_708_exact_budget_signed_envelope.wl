Module[{cheap={1,2,3},macro={4,5,6},w={1/5,3/4,9/10,4/5,2/3,1},x={1/10,1/5,1/4,3/10,3/10,3/10},s=1/10,b=1/4,c1=3,all,load,cost,u,l,v,h,f,tax,ff,gg,feas,check},
all=Subsets[Range[6]];load[A_]:=Total[w[[A]]];cost[A_]:=Total[x[[A]]];u[A_]:=Max[0,s+load[A]-1];l[A_]:=Max[0,s+load[A]-2];
v[A_,B_]:=Module[{t=s+load[A],r=Floor[(1-cost[A])/(3/10)]},If[t>=1,t+load[B]-1,If[EvenQ[r-Length[B]],Max[0,t+load[B]-2],Max[0,t+load[B]-1]]]];
h[A_,E_]:=If[cost[Union[A,E]]>1,0,Total[Table[(-1)^(Length[E]-Length[J])v[A,J],{J,Subsets[E]}]]];
f[D_,E_]:=If[cost[Union[D,E]]>1,0,Total[Table[(-1)^(Length[D]-Length[A])h[A,E],{A,Subsets[D]}]]];
tax[D_,E_]:=If[1-b<cost[Union[D,E]]<=1,4^Length[D] c1^Length[E],0];
ff[B_]:=Total[f[Intersection[#,cheap],Intersection[#,macro]]&/@Subsets[B]];
gg[B_]:=ff[B]-Total[tax[Intersection[#,cheap],Intersection[#,macro]]&/@Subsets[B]];
feas=Select[all,cost[#]<=1&];
check={Length[all],Count[Table[gg[B]<=u[B],{B,all}],False],Length[feas],Count[Table[ff[B]==v[Intersection[B,cheap],Intersection[B,macro]],{B,feas}],False],Count[Table[Abs[f[Intersection[D,cheap],Intersection[D,macro]]-tax[Intersection[D,cheap],Intersection[D,macro]]]<=7^Length[D],{D,all}],False]};
Print[check]];

Module[{m=1/10,w=4/5,sets=Subsets[Range[4]],mu,prod,l,ex,ey,tail,k=1/1000,c=7,K=1/2},
mu[S_]:=If[Length[S]>3,0,Sum[(-1)^j Binomial[4-Length[S],j] m^(Length[S]+j),{j,0,3-Length[S]}]];
prod[S_]:=m^Length[S](1-m)^(4-Length[S]);l[S_]:=Max[0,w Length[S]-2];
ex=Total[(mu[#] l[#])&/@sets];ey=Total[(prod[#] l[#])&/@sets];tail=k (2k)^4/24/(1-2k/5);
Print[{Min[mu/@sets],Total[mu/@sets],ex,ey,ex-ey,TrueQ[ex-ey==2 m^4/5],TrueQ[(2/5)k^4/24>tail],Factor[Sum[n c^n K^(n-1)/(n-1)!,{n,1,Infinity}]]}]];

Module[{cheap={1,2},macro={3,4,5},x={1/5,1/4,2/5,2/5,3/5},w={1/4,3/4,4/5,2/3,1},s=1/10,b=1/4,all,co,ww,hh,ff,tt,fun,tax,raw,v,checks,grid,ineq},
all=Subsets[Range[5]];co[A_]:=Total[x[[A]]];ww[A_]:=Total[w[[A]]];
hh[A_,E_]:=If[co[Union[A,E]]>1,0,Which[E=={},s+ww[A]-1,Length[E]==1,ww[E],True,0]];
ff[D_,E_]:=If[co[Union[D,E]]>1,0,Total[Table[(-1)^(Length[D]-Length[A])hh[A,E],{A,Subsets[D]}]]];
tt[D_,E_]:=If[1-b<co[Union[D,E]]<=1,4^Length[D],0];
raw[B_]:=Total[ff[Intersection[#,cheap],Intersection[#,macro]]&/@Subsets[B]];
tax[B_]:=Total[tt[Intersection[#,cheap],Intersection[#,macro]]&/@Subsets[B]];
fun[B_]:=Total[hh[Intersection[B,cheap],#]&/@Subsets[Intersection[B,macro]]];
v[B_]:=Max[0,s+ww[B]-1];
checks={Length[all],Count[Table[Abs[raw[B]-fun[B]]<=tax[B],{B,all}],False],Count[Table[raw[B]-tax[B]<=v[B],{B,all}],False],raw[{}],tax[{}]};
grid=Tuples[Range[0,4]/4,4];
ineq=Count[Table[Module[{W=Total[z],s1=Total[Map[Times@@#&,Subsets[z,{3}]]]},Max[0,W-2]<=s1],{z,grid}],False];
Print[{checks,Length[grid],ineq}]];

Module[{mm,gg,vv,aa,xx,cc,kk,expr1,expr2,expr3},
expr1=Expand[(mm-2)^2+vv-(mm+2gg)^2];
expr2=FullSimplify[(xx^2/aa+aa)/4-xx/2==(aa-xx)^2/(4aa),Assumptions->aa>0&&xx>=0];
expr3=FullSimplify[Sum[cc^j j kk^(j-1)/Factorial[j-1],{j,1,Infinity}]==cc (1+cc kk) Exp[cc kk],Assumptions->cc>0&&kk>=0];
Print[{expr1,expr2,expr3,Expand[4(1-gg^2)-(3+4gg)mm]}]];
