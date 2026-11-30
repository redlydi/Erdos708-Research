Module[{f,base,cap,aa,g,grid=Range[0,4]/4,checks,local,ex,costs,wt,mix,mb,sets,admissible,coeff},
 f[x_]:=Max[0,x-1];
 base[s_,z_]:=f[s+z];
 cap[s_,z_]:=Min[1-s,z];
 aa[s_,z_,u_]:=Min[cap[s,z],Max[0,u-Max[0,1-s-z]]];
 g[s_,z_,ls_]:=If[cap[s,z]==0,base[s,z],With[{l=aa[s,z,#]&/@ls},base[s,z]+Total[l]-Total[(Times@@#)&/@Subsets[l,{2}]]/cap[s,z]]];
 checks=Flatten[Table[With[{v=base[s,a]+g[s,b,{a}]+g[s,c,{a,b}]+g[s,d,Take[{a,b,c},k]]},v>=0&&v>=Max[0,s+a+b+c+d-2]],{s,Most[grid]},{a,grid},{b,grid},{c,grid},{d,grid},{k,2,3}]];
 local=Flatten[Table[Total[l]-Total[(Times@@#)&/@Subsets[l,{2}]]<=Min[1,Total[l]],{k,0,6},{l,Select[Tuples[grid,k],OrderedQ]}]];
 costs={1/100,4/100,24/100,28/100,28/100};wt=ConstantArray[1,5];
 mix=Total[Table[With[{l=Select[Range[i-1],costs[[i]]+2 costs[[#]]<=1&],m=Select[Range[i-1],costs[[i]]+4 costs[[#]]<=1&]},Length[l]-Binomial[Length[l],2]+Binomial[Length[m],3]-Binomial[Length[m],4]],{i,1,5}]];
 {Length[checks],And@@checks,Length[local],And@@local,Total[costs],mix,Total[wt]-2}
]
