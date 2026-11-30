Module[{sets,cc,ww,tt,coef,poly,pp,qq,g,v,b,w,feas,tests=0,bad=0,sufbad=0,loc=0,locbad=0,rr,critical,kstar,n=6,first,slack,cs,qs},
 SeedRandom[70822];sets=Subsets[Range[n]];
 Do[cc=Sort[RandomInteger[{1,12},n]]/20;
 ww=RandomInteger[{0,8},n]/8;tt=2 ww(1-ww);
 coef=Association[Table[d->If[Length[d]==0,0,If[And@@Table[OddQ[k]||Total[cc[[Take[Reverse[d],k]]]]+cc[[Reverse[d][[k]]]]<=1,{k,1,Length[d]}],(-1)^(Length[d]-1),0]],{d,sets}]];
 poly[bb_,ws_]:=Total[Table[coef[d] (Times@@ws[[d]]),{d,Rest[Subsets[bb]]}]];
 Do[w=Total[ww[[b]]];v=Total[ww[[b]](1-ww[[b]])];pp=poly[b,ww];qq=poly[b,tt]/2;g=w-pp-qq;feas=Total[cc[[b]]]<=1;rr=Max[0,w-2]-g;
 tests++;If[g>Max[0,w-1]||(feas&&rr>Min[v,5/8]),bad++];
 If[feas,first=Select[Range[2,Length[b],2],Total[cc[[Take[b,-#]]]]+cc[[b[[-#]]]]>1&];kstar=If[first=={},0,First[first]];
 critical[ws_]:=If[kstar==0,0,(Times@@ws[[Take[b,-kstar]]]) (Times@@(1-ws[[Drop[b,-kstar]]]))];
 If[pp!=1-(Times@@(1-ww[[b]]))+critical[ww]||2qq!=1-(Times@@(1-tt[[b]]))+critical[tt],sufbad++];
 If[w>=2,loc++;If[rr>0,locbad++]]],
 {b,sets}],{trial,60}];
 {tests,bad,sufbad,loc,locbad}
]

Module[{dists,m,v,j,tests=0,bad=0,ps,cs,mat},
 dists=Select[Tuples[Range[0,6],5],Total[#]==6&]/6;
 Do[m=Range[0,4].d;v=(Range[0,4]^2).d-m^2;j=Range[0,3].Rest[d]-Max[0,m-1];tests++;If[j>v/2,bad++],{d,dists}];
 ps={1/2,1/2};cs=-1/4;mat={{1/4,cs},{cs,1/4}};
 {tests,bad,Total[ps(1-ps)]/2+cs, {1/101,1/103}.mat.{1/101,1/103}>=0,
  1+3/2+(3/2)^2/2+(3/2)^3/6>4,1+1+1/2+1/6+1/24>8/3}
]
