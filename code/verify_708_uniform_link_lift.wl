Module[{hinge,marg,uniform,grid,unTests=0,unBad=0,liftTests=0,liftBad=0,c={2,2,2,2,2,11,13},budget=20,n=7,w,s,b,all,ok,link,rank,val,g,cBad={8,9,8,19,13},budBad=47,fac,cone,rest,counts},
 hinge[x_]:=Max[0,x-1];
 marg[v_,z_,t_]:=Max[0,v+z-t]-Max[0,v-t];
 uniform[bb_,r_,lo_,hi_]:=If[Length[bb]<=r,If[EvenQ[r-Length[bb]],lo[bb],hi[bb]],Total[Table[(-1)^(r-Length[dd]) Binomial[Length[bb]-Length[dd]-1,r-Length[dd]] If[EvenQ[r-Length[dd]],lo[dd],hi[dd]],{dd,Subsets[bb,{0,r}]}]]];
 SeedRandom[708];all=Subsets[Range[n]];
 Do[w=RandomInteger[{0,10},n]/10;s=RandomInteger[{0,9}]/10;
 Do[Do[g=uniform[b,rr,Function[dd,Max[0,s+Total[w[[dd]]]-2]],Function[dd,hinge[s+Total[w[[dd]]]]]];unTests++;If[g>hinge[s+Total[w[[b]]]]||(Length[b]<=rr&&g<Max[0,s+Total[w[[b]]]-2]),unBad++],{b,all}],{rr,0,n}];
 Do[g=Total[Table[link=Select[Range[q-1],c[[#]]<=budget-c[[q]]&];rank=Max[Length/@Select[Subsets[link],Total[c[[#]]]<=budget-c[[q]]&]];
 uniform[Intersection[b,link],rank,Function[dd,marg[s+Total[w[[dd]]],w[[q]],2]],Function[dd,marg[s+Total[w[[dd]]],w[[q]],1]]],{q,b}]];
 liftTests++;If[g>hinge[s+Total[w[[b]]]]||(Total[c[[b]]]<=budget&&g<Max[0,s+Total[w[[b]]]-2]),liftBad++],{b,all}],{trial,10}];
 counts=Table[link=Select[DeleteCases[Range[5],q],cBad[[#]]<=budBad-cBad[[q]]&];fac=Select[Subsets[link],Total[cBad[[#]]]<=budBad-cBad[[q]]&];cone=Intersection@@Select[fac,Function[dd,!AnyTrue[Complement[link,dd],Total[cBad[[Append[dd,#]]]]<=budBad-cBad[[q]]&]]];rest=DeleteDuplicates[Complement[#,cone]&/@fac];{Length[cone],Length[rest],Total[Table[Binomial[Length[link]-Length[cone],k],{k,0,Max[Length/@rest]}]]},{q,5}];
 {unTests,unBad,liftTests,liftBad,counts,Total[Table[(-1)^(8-j)Binomial[9,j]Min[j,If[j==8,10,5]],{j,0,8}]]}
]
