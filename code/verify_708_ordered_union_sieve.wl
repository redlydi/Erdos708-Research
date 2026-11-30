Module[{sets,upper,lower,val,good,tests=0,bad=0,bt=0,bbad=0,cs,ws,un,fr,ub,lb,gg,cap1,cap2},
 val[dd_,cc_]:=Total[cc[[dd]]];
 upper[bb_,cc_,r_]:=Total[(-1)^(Length[#]-1)&/@Select[Rest[Subsets[bb]],Function[dd,And@@Table[OddQ[k]||val[Take[Reverse[dd],k],cc]+cc[[Reverse[dd][[k]]]]<=r,{k,1,Length[dd]}]]]];
 lower[bb_,cc_,r_]:=Total[(-1)^(Length[#]-1)&/@Select[Rest[Subsets[bb]],Function[dd,And@@Table[EvenQ[k]||val[Take[Reverse[dd],k],cc]+cc[[Reverse[dd][[k]]]]<=r,{k,1,Length[dd]}]]]];
 Do[cs=cc/12;sets=Subsets[Range[Length[cs]]];
 Do[bt++;ub=upper[bb,cs,1];lb=lower[bb,cs,1];If[ub<Boole[bb!={}]||lb>Boole[bb!={}]||(val[bb,cs]<=1&& (ub>Min[Length[bb],2]||lb<0||(EvenQ[Length[bb]]&&bb!={}&&lb!=1)||(OddQ[Length[bb]]&&ub!=1))),bbad++],{bb,sets}];
 Do[ws=ww/2;un=Flatten[Position[ws,1]];fr=Flatten[Position[ws,1/2]];good=Select[sets,val[#,cs]<=1&];If[Max[Total[ws[[Intersection[#,fr]]]]&/@good]<=1,
 Do[gg=Length[Intersection[bb,un]]-upper[Intersection[bb,un],cs,1]+Total[(ws[[#]]lower[Intersection[bb,un],cs,1-cs[[#]]])&/@Intersection[bb,fr]];
 cap1=Max[0,Total[ws[[bb]]]-1];cap2=Max[0,Total[ws[[bb]]]-2];tests++;If[gg>cap1||(val[bb,cs]<=1&&gg<cap2),bad++],{bb,sets}]],{ww,Tuples[{1,2},Length[cs]]}],{cc,Select[Tuples[Range[1,6],4],OrderedQ]}];{bt,bbad,tests,bad}]
