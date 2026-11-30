(* Exact rational tests accompanying anchored certificates and quadratic overlap compensation. *)
ClearAll["Global"<>FromCharacterCode[96]<>"*"];
subs[b_]:=Select[Range[0,b],BitAnd[#,b]==#&];
bits[b_,n_]:=Reverse[IntegerDigits[b,2,n]];
pos[x_]:=Max[x,0];
lower[c_,u_,b_]:=Module[{n=Length[c],ds,ok,cf},
ds=Rest[subs[b]];
ok[d_]:=Module[{ii=Flatten[Position[bits[d,n],1]],suf},
suf=Table[Take[ii,-j],{j,1,Length[ii]}];
And@@Table[If[OddQ[Length[e]],Total[c[[e]]]+c[[First[e]]]<=1,True],{e,suf}]];
cf[d_]:=Module[{ii=Flatten[Position[bits[d,n],1]]},(-1)^(Length[ii]-1) Times@@u[[ii]]];
Total[cf/@Select[ds,ok]]];
tax[c_,u_,b_]:=bits[b,Length[c]].u-lower[c,u,b];
taxBound[c_,u_,b_]:=Module[{ii=Flatten[Position[bits[b,Length[c]],1]]},
Total[Table[If[c[[i]]>1/2,u[[i]],0],{i,ii}]]+2 Total[Times@@u[[#]]&/@Subsets[ii,{2}]]];
data={{{1,2,3,4,5,7}/12,{1,2,3,4,5,6}/6},{{1,1,1,2,3,4}/10,{2,5,3,4,1,2}/5},{{2,3,5,6,7,9}/16,{1,3,2,4,1,4}/4}};
taxChecks=Table[Module[{c=e[[1]],u=e[[2]],n=Length[e[[1]]],all,feas},
all=Range[0,2^n-1];feas=Select[all,bits[#,n].c<=1&];
{Length[all],Count[Table[tax[c,u,b]>=pos[bits[b,n].u-1],{b,all}],False],
Length[feas],Count[Table[0<=tax[c,u,b]<=taxBound[c,u,b],{b,feas}],False]}],{e,data}];
anchor[n_,r_,w_,c_,s_]:=Module[{all=Range[0,2^n-1],k,g,a,G,U,L},
k=Select[all,DigitCount[#,2,1]<=r&];U[b_]:=pos[s+bits[b,n].w-1];L[b_]:=pos[s+bits[b,n].w-2];
g[b_]:=If[EvenQ[r-DigitCount[b,2,1]],Max[L[b],U[BitAnd[b,c]]],U[b]];
a[d_]:=Total[Table[(-1)^(DigitCount[d,2,1]-DigitCount[e,2,1])g[e],{e,subs[d]}]];
G[b_]:=Total[a/@Select[k,BitAnd[#,b]==#&]];
{Length[all],Count[Table[G[b]<=U[b],{b,all}],False],Length[k],Count[Table[G[b]>=Max[L[b],U[BitAnd[b,c]]],{b,k}],False],Count[Table[G[b]==U[b],{b,subs[c]}],False]}];
anchorChecks={anchor[6,3,{1,3,4,6,7,8}/8,7,0],anchor[7,4,{1,3,4,6,7,8,2}/8,15,2/5],anchor[6,2,{1,3,4,6,7,8}/8,3,1/2]};
spare=Sum[(-1)^(4-j) Binomial[6-j-1,4-j] Binomial[6,j] If[j>=2,1/2,0],{j,0,3}];
Print[{taxChecks,anchorChecks,spare,1/2,spare-1/2}];

ClearAll["Global"<>FromCharacterCode[96]<>"*"];
subs[b_]:=Select[Range[0,b],BitAnd[#,b]==#&];
bits[b_,n_]:=Reverse[IntegerDigits[b,2,n]];
pos[x_]:=Max[x,0];
w={4/5,3/4,2/3,1,3/4}; c={1/5,1/5,1/5,11/20,11/20}; all=Range[0,31]; common=7; blocks={15,23};
u[b_]:=pos[bits[b,5].w-1]; l[b_]:=pos[bits[b,5].w-2];
lg[b_]:=If[EvenQ[3-DigitCount[b,2,1]],Max[l[b],u[BitAnd[b,common]]],u[b]];
cf[d_]:=Total[Table[(-1)^(DigitCount[d,2,1]-DigitCount[e,2,1])lg[e],{e,subs[d]}]];
loc[b_,p_]:=Total[cf/@Select[subs[BitAnd[b,p]],DigitCount[#,2,1]<=3&]];
gg[b_]:=Total[loc[b,#]&/@blocks]-u[BitAnd[b,common]];
feas=Select[all,bits[#,5].c<=1&];
glue={Length[all],Count[Table[gg[b]<=u[b],{b,all}],False],Length[feas],Count[Table[gg[b]>=l[b],{b,feas}],False],bits[common,5].w,u[common],gg[31],u[31]};
topChecks=Table[Module[{n=5,w0={1,2,4,6,7}/7,r0=r,ss=s,k0},
 k0=Select[Range[0,31],DigitCount[#,2,1]==r0&];
 Count[Table[Total[Table[(-1)^(r0-DigitCount[e,2,1]) If[EvenQ[r0-DigitCount[e,2,1]],pos[ss+bits[e,n].w0-2],pos[ss+bits[e,n].w0-1]],{e,subs[b]}]]<=0,{b,k0}],False]],
{r,1,5},{s,{0,1/3,2/3}}];
c2={2,2,9,9,13,14,15,17}; w2={1,6,10,8,8,8,8,6}/10;n2=8;all2=Range[0,255];
val[b_]:=If[b==0,0,pos[bits[b,n2].w2-w2[[Max[Flatten[Position[bits[b,n2],1]]]]]-1]];
coeff[d_]:=Total[Table[(-1)^(DigitCount[d,2,1]-DigitCount[e,2,1])val[e],{e,subs[d]}]];
trunc=Total[coeff/@Select[all2,bits[#,n2].c2<=28&]];
Print[{glue,topChecks,trunc,pos[Total[w2]-1],trunc-pos[Total[w2]-1]}];

ClearAll["Global"<>FromCharacterCode[96]<>"*"];
subs[b_]:=Select[Range[0,b],BitAnd[#,b]==#&];
bits[b_,n_]:=Reverse[IntegerDigits[b,2,n]];
pos[x_]:=Max[x,0];
n=7;c=ConstantArray[1/5,n];w={1,3,4,5,6,7,8}/8;all=Range[0,2^n-1];
blocks={15,60,113};weights={1,2/3,1/2};
u[b_]:=pos[bits[b,n].w-1];l[b_]:=pos[bits[b,n].w-2];
lower[mask_,b_]:=Module[{dlist=Rest[subs[BitAnd[mask,b]]],ix,ok,cf},
ok[d_]:=Module[{ii=Flatten[Position[bits[d,n],1]],suf},
suf=Table[Take[ii,-j],{j,1,Length[ii]}];
And@@Table[If[OddQ[Length[e]],Total[c[[e]]]+c[[First[e]]]<=1,True],{e,suf}]];
cf[d_]:=Module[{ii=Flatten[Position[bits[d,n],1]]},(-1)^(Length[ii]-1) Times@@w[[ii]]];
Total[cf/@Select[dlist,ok]]];
tax[mask_,b_]:=bits[BitAnd[mask,b],n].w-lower[mask,b];
levels=Sort[DeleteDuplicates[Join[{0,1},weights]]];
layer[t_,b_]:=Module[{active=Pick[blocks,Map[#>=t&,weights],True],seen=0,v=0,over},
Do[over=BitAnd[p,seen];v+=u[BitAnd[b,p]]-tax[over,b];seen=BitOr[seen,p],{p,active}];v];
layerTax[t_,b_]:=Module[{active=Pick[blocks,Map[#>=t&,weights],True],seen=0,v=0,over},
Do[over=BitAnd[p,seen];v+=tax[over,b];seen=BitOr[seen,p],{p,active}];v];
gg[b_]:=Total[Table[(levels[[j+1]]-levels[[j]])layer[(levels[[j+1]]+levels[[j]])/2,b],{j,Length[levels]-1}]];
tt[b_]:=Total[Table[(levels[[j+1]]-levels[[j]])layerTax[(levels[[j+1]]+levels[[j]])/2,b],{j,Length[levels]-1}]];
feas=Select[all,bits[#,n].c<=1&];
check={Length[all],Count[Table[gg[b]<=u[b],{b,all}],False],Length[feas],Count[Table[gg[b]>=weights.(l[BitAnd[b,#]]&/@blocks)-tt[b],{b,feas}],False]};
n=6;c={1/5,1/5,1/5,11/20,11/20,11/20};w={4/5,3/4,2/3,1,3/4,1/2};all=Range[0,63];common=7;blocks={11,22,37};feas=Select[all,bits[#,n].c<=1&];
g2[b_]:=u[BitAnd[b,common]]+Total[(u[BitAnd[b,#]]-u[BitAnd[b,#,common]])&/@blocks];
lb2[b_]:=u[BitAnd[b,common]]+Total[(pos[l[BitAnd[b,#]]-u[BitAnd[b,#,common]]])&/@blocks];
Print[{check,{Length[all],Count[Table[g2[b]<=u[b],{b,all}],False],Length[feas],Count[Table[g2[b]>=lb2[b],{b,feas}],False]}}];
