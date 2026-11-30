Module[{w,grid=Range[0,4]/4,tests=0,bad=0,src={5,6,11,12,17,18,24,35,36,41,42,48},tar={0,3,9,10,21,22,28,33,34,40,43,52},c={7,6,13,10,15,7},cap=26,load,feas,mom},
 Do[tests++;If[Min[Total[w],1]-1+Times@@(1-w)>Total[w (1-w)]/2,bad++],{k,0,6},{w,Select[Tuples[grid,k],OrderedQ]}];
 load[b_]:=IntegerDigits[b,2,6].Reverse[c];
 feas=Select[Range[0,63],load[#]<=cap&];
 mom[l_,d_]:=Count[l,b_/;BitAnd[b,d]==d];
 {tests,bad,Length[src],Length[tar],Length[feas],And@@(load[#]<=cap&/@src),And@@Table[mom[src,d]==mom[tar,d],{d,feas}],Count[src,b_/;DigitCount[b,2,1]>=2],Count[tar,b_/;b>0],Total[(Max[0,DigitCount[#,2,1]-2]&)/@src],Total[(Max[0,DigitCount[#,2,1]-1]&)/@tar]}
]
