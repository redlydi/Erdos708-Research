(* Exact finite supplements, not universal proofs. *)
Module[{S,T,P,f,diff,sets,pr,co,cheap,high,R,all,U,L,slice,coeff,poly,tax,G,feas,check,margin,tail},
f[z_,p_]:=Max[0,Length[Intersection[z,p]]-1];
sets=Subsets[Range[4]];S={1,2,3};T={2,3,4};
diff=Min[Table[f[Union[S,T],P]+f[Intersection[S,T],P]-f[S,P]-f[T,P],{P,sets}]];
pr={1/2,3/4,2/3,4/5,3/5};co={1/10,1/10,1/10,1/4,1/4};cheap={1,2,3};high={4,5};R=2;all=Subsets[Range[5]];
U[z_]:=Max[0,Total[pr[[z]]]-1];L[z_]:=Max[0,Total[pr[[z]]]-2];
slice[z_,q_]:=U[Union[z,q]];
coeff[z_,q_]:=Total[Table[(-1)^(Length[z]-Length[S0])slice[S0,q],{S0,Subsets[z]}]];
poly[z_]:=Total[coeff[#,Intersection[z,high]]&/@Select[Subsets[Intersection[z,cheap]],Length[#]<R&]];
tax[z_]:=R 3^R Binomial[Length[Intersection[z,cheap]],R] (1+3)^Length[Intersection[z,high]];
G[z_]:=poly[z]-tax[z];feas=Select[all,Total[co[[#]]]<=1&];
check={Count[Table[G[z]<=U[z],{z,all}],False],Count[Table[G[z]==U[z],{z,Select[feas,Length[Intersection[#,cheap]]<R&]}],False]};
margin=1/384-4 (3/10^6)(1/2);tail=2^(-20) Exp[7/2];
Print[{diff,check,margin,margin>0,N[tail],N[1/32-tail]}]];

Module[{P=Range[7],cheap=Range[3],high=Range[4,7],w={1/5,7/10,9/10,3/4,2/3,4/5,1},x={1/20,1/20,1/20,9/25,9/25,9/25,9/25},s=1/10,R=3,ss,hh,all,up,lo,v,ac,cf,gg,good,checks},
ss=Select[Subsets[cheap],Length[#]<R&];hh=Select[Subsets[high],Total[x[[#]]]<=1-R/20&];all=Subsets[P];
up[t_,B_]:=Max[0,t+Total[w[[B]]]-1];lo[t_,B_]:=Max[0,t+Total[w[[B]]]-2];
v[A_,B_]:=Module[{t=s+Total[w[[A]]]},If[t>=1,up[t,B],If[EvenQ[2-Length[B]],lo[t,B],up[t,B]]]];
ac[A_,B_]:=Total[Table[(-1)^(Length[B]-Length[E]) v[A,E],{E,Subsets[B]}]];
cf[D_]:=Module[{a=Intersection[D,cheap],b=Intersection[D,high]},If[!MemberQ[hh,b],0,Which[Length[a]==R,-R 3^R 3^Length[b],Length[a]<R,Total[Table[(-1)^(Length[a]-Length[A])ac[A,b],{A,Subsets[a]}]],True,0]]];
gg[B_]:=Total[cf/@Subsets[B]];
good=Select[all,Length[Intersection[#,cheap]]<R&&Total[x[[Intersection[#,high]]]]<=1-R/20&];
checks={Length[all],Count[Table[gg[B]<=up[s,B],{B,all}],False],Length[good],Count[Table[gg[B]>=lo[s,B],{B,good}],False],Count[Table[Total[x[[D]]]>1&&cf[D]!=0,{D,all}],True],Count[Table[Abs[cf[D]]<=6^Length[D],{D,all}],False],cf[{}]};
Print[checks]];
