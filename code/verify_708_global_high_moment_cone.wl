(* Exact checks for global high-moment cone report. *)
ClearAll["Global\`*"];
masks=Range[0,15];
bits[b_]:=Reverse[IntegerDigits[b,2,4]];
w={1/2,3/4,2/5,2/5};
mu={13,15,0,0}; nu={2,5,9,12};
meet[b_,s_]:=DigitCount[BitAnd[b,s],2,1];
binary=Table[Total[Min[meet[#,s],2]&/@mu]-Total[Min[meet[#,s],1]&/@nu],{s,masks}];
capgap=Total[Min[bits[#].w,1]&/@nu]-Total[Min[bits[#].w,2]&/@mu];
single=Table[Total[meet[#,2^i]&/@mu]==Total[meet[#,2^i]&/@nu],{i,0,3}];
trunc[k_,r_]:=Module[{t=Join[{0,1},r Range[k]],c,pos,neg},
 c=Table[(-1)^(k+1)/(Times@@(t[[j]]-Delete[t,j])),{j,Length[t]}];
 pos=Map[Max[#,0]&,c];neg=Map[Max[-#,0]&,c];
 {Prepend[Table[Total[c t^d],{d,1,k}],Total[c]],neg.Map[Min[#,1]&,t]-pos.Map[Min[#,2]&,t]}];
m=5;v=1/4;src=4;full=2/5;one=6;pad=12/5;
ratio={src/Binomial[m,2]==full,src 2/m==one/m+full,src+pad==one+full,src v,one v+full(m-1+v),(1+v)/v};
Print[{single,binary,capgap}];
Print[Table[trunc[k,20],{k,1,6}]];
Print[ratio];
