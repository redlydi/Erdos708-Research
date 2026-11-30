Module[{n=7,sets,c,w,v,theta,b,coef,p,edge,j,g,lin,xor,iso,nu,adj,tests=0,bad=0,low=0,lowbad=0,isoBad=0,feas,repair,tri,tribad=0},
 SeedRandom[70824];sets=Subsets[Range[n]];
 coef[d_,cc_,r_]:=If[d=={},0,If[cc[[Last[d]]]<=r&&And@@Table[OddQ[k]||Total[cc[[Take[Reverse[d],k]]]]+cc[[Reverse[d][[k]]]]<=r,{k,1,Length[d]}],(-1)^(Length[d]-1),0]];
 Do[c=Sort[RandomInteger[{1,12},n]]/20;w=RandomInteger[{0,8},n]/8;v=w(1-w);theta=2v;
 edge=Select[Subsets[Range[n],{2}],coef[#,c,1]==-1&];
 j[e_]:=Min[Times@@w[[e]],Times@@(1-w[[e]])];
 p[bb_,ws_]:=Total[Table[coef[d,c,1](Times@@ws[[d]]),{d,Rest[Subsets[bb]]}]];
 adj[i_,bb_]:=Select[DeleteCases[bb,i],MemberQ[edge,Sort[{i,#}]]&];
 nu[bb_,r_]:=Total[coef[#,c,r]&/@Rest[Subsets[bb]]];
 Do[g=Total[w[[b]]]-p[b,w]-Total[j/@Select[edge,SubsetQ[b,#]&]];
 xor=Total[w[[b]]]-p[b,w]-p[b,theta]/2;
 repair=xor+Total[Table[v[[i]](1-nu[adj[i,b],1-c[[i]]]),{i,b}]];
 feas=Total[c[[b]]]<=1;tests++;
 If[g>Max[0,Total[w[[b]]]-1],bad++];
 If[repair>Max[0,Total[w[[b]]]-1],isoBad++];
 If[feas&&Length[b]<=2,low++;If[g<0,lowbad++]];
 tri=Total[Table[Total[j/@Select[edge,SubsetQ[d,#]&]],{d,Subsets[b,{3}]}]];
 If[feas&&Max[0,Total[w[[b]]]-2]-g>tri,tribad++],
 {b,sets}],{trial,40}];
 {tests,bad,low,lowbad,isoBad,tribad}
]

Module[{c={1,1,3,6,7,7,8,10}/20,w={1,0,7,8,8,8,8,5}/8,n=8,all,k,a,p,coef,g,feas,order,dd,r,alpha,neigh,target,orig,pair,iso,small,cc,ww,rr},
 all=Subsets[Range[n]];
 a[d_,cs_,R_]:=If[d=={},0,If[cs[[Last[d]]]<=R&&And@@Table[OddQ[j]||Total[cs[[Take[Reverse[d],j]]]]+cs[[Reverse[d][[j]]]]<=R,{j,1,Length[d]}],(-1)^(Length[d]-1),0]];
 p[b_,ws_,cs_,R_]:=Total[Table[a[e,cs,R] (Times@@ws[[e]]),{e,Rest[Subsets[b]]}]];
 coef=Association[Table[d->If[d=={},0,If[Length[d]==1,w[[First[d]]],0]-a[d,c,1] ((Times@@w[[d]])+(Times@@(2w[[d]](1-w[[d]])))/2)],{d,all}]];
 g[b_]:=Total[coef[#]&/@Subsets[b]];
 feas=Select[all,Total[c[[#]]]<=1&];order=SortBy[Rest[feas],{Length[#]&,Total[2^(#-1)]&}];
 Do[alpha=Max[0,Max[0,Total[w[[dd]]]-2]-g[dd]];
 If[alpha>0,r=1-Total[c[[dd]]];coef[dd]+=alpha;neigh=Select[Complement[Range[n],dd],c[[#]]<=r&];Do[coef[Sort[Join[dd,e]]]-=alpha a[e,c,r],{e,Rest[Subsets[neigh]]}]],{dd,order}];
 target={1,4,5,6,7};
 cc=ConstantArray[1/10,5];ww=ConstantArray[1/2,5];small=Range[5];pair=Total[ww]-p[small,ww,cc,1]-Binomial[5,2]/4;
 {target,Total[c[[target]]],Total[w[[target]]],g[target],Max[0,Total[w[[target]]]-1],And@@(g[#]>=Max[0,Total[w[[#]]]-2]&/@feas),pair,Max[0,Total[ww]-2],{2,1,2}}]
