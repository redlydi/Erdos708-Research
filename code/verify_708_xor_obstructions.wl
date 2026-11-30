Module[{n=7,c={2,3,4,5,7,9,10}/20,w={3,6,5,5,5,7,6}/8,sets,t,coef,p,g,vals,ac,target,b=46,mask,idx,orig,clip,upp},
 sets=Subsets[Range[n]];t=2w(1-w);
 coef[d_]:=If[d=={},0,If[And@@Table[OddQ[k]||Total[c[[Take[Reverse[d],k]]]]+c[[Reverse[d][[k]]]]<=1,{k,1,Length[d]}],(-1)^(Length[d]-1),0]];
 p[d_,v_]:=Total[Table[coef[e](Times@@v[[e]]),{e,Rest[Subsets[d]]}]];
 g[d_]:=Total[w[[d]]]-p[d,w]-p[d,t]/2;
 vals[d_]:=Max[0,g[d]];
 ac[d_]:=Total[Table[(-1)^(Length[d]-Length[e]) vals[e],{e,Subsets[d]}]];
 idx=Pick[Range[n],Reverse[IntegerDigits[b,2,n]],1];
 orig=g[idx];clip=Total[ac/@Select[Subsets[idx],Total[c[[#]]]<=1&]];upp=Max[0,Total[w[[idx]]]-1];
 {idx,Total[c[[idx]]],Total[w[[idx]]],orig,clip,upp,clip-upp}
]

Module[{c={2,3,4,5,7,9,10}/20,w={3,6,5,5,5,7,6}/8,n=7,a,sel,sys,d={2,3,4,6},cs},
 a[b_]:=Total[Table[If[And@@Table[OddQ[k]||Total[c[[Take[Reverse[e],k]]]]+c[[Reverse[e][[k]]]]<=1,{k,1,Length[e]}],(-1)^(Length[e]-1),0],{e,Rest[Subsets[b]]}]];
 sel[b_,t_,rev_]:=Module[{o=If[rev,Reverse[b],b],p=t,z={}},Do[If[Floor[p+w[[i]]]>Floor[p],AppendTo[z,i]];p+=w[[i]],{i,o}];Sort[z]];
 sys[b_,rev_]:=Total[Table[a[sel[b,t/8,rev]],{t,0,7}]]/8;
 cs=Table[Total[Table[(-1)^(Length[d]-Length[b])sys[b,rev],{b,Subsets[d]}]],{rev,{False,True}}];
 {Total[c[[d]]],cs}
]
