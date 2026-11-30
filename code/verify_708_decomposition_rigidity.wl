(* Exact checks for stage 4.5. Independent modules; finite checks, not proofs. *)
Module[{cost={26,26,26,26,35,35,35}/100,full=Range[7],faces,cone,uniform,f,shape,blocks,aa,grid,pos,binary,viol,cycleViol,mass,A,B,mixed},
faces[P_]:=Select[Subsets[P],Total[cost[[#]]]<=1&];
cone[P_]:=Select[P,Function[i,AllTrue[faces[P],MemberQ[#,i]||Total[cost[[Append[#,i]]]]<=1&]]];
uniform[P_]:=Module[{ff=faces[P]},Length[ff]==Sum[Binomial[Length[P],j],{j,0,Max[Length/@ff]}]];
f=faces[full];shape={Max[Length/@f],Length[Select[f,Length[#]==3&]],cone[full],uniform[full]};
blocks={{1,2},{2,3},{1,3}};aa={2/3,2/3,2/3};pos[x_]:=Max[0,x];
binary=Table[aa.(pos[Length[Intersection[S,#]]-1]&/@blocks)<=pos[Length[S]-1],{S,Subsets[Range[3]]}];
grid=Tuples[Range[0,4]/4,3];
viol=Count[Table[aa.(pos[Total[w[[#]]]-1]&/@blocks)>pos[Total[w]-1],{w,grid}],True];
cycleViol=Count[Table[Total[pos[Total[w[[#]]]-1]&/@blocks]-pos[Total[w]-1]>Times@@w,{w,grid}],True];
mass={1/101,1/103,1/107,1/109,1/113,1/127,1/131};A=Range[4];B=Range[5,7];
mixed=Select[Subsets[full,{3}],0<Length[Intersection[#,A]]<3&];
Print[{shape,Length[mixed],And@@binary,Length[grid],viol,cycleViol,Total[Times@@mass[[#]]&/@mixed]>0}]];

Module[{mass,blocks,aa,levels,layer,stat,stats,ks,ee,qt,bb,miss,ss,gap,rhs,ok},
mass={2,3,5,7,11,13}/41;
blocks={{1,2,3,4},{2,3,5},{1,4,5,6},{2,6}};
aa={1,3/4,1/2,1/3};ks=Total[mass];levels=Sort[DeleteDuplicates[Join[{0,1},aa]]];
layer[t_]:=Pick[blocks,Map[#>=t&,aa],True];
stat[t_]:=Module[{act=layer[t],seen={},p,over,q=0,s=0,b=0,m=0,pairs},
Do[p=Total[mass[[j]]];over=Intersection[j,seen];q+=Total[mass[[over]]]^2;s+=p^2;b=Max[b,p];seen=Union[seen,j],{j,act}];
pairs=Subsets[Range[Length[mass]],{2}];m=Total[Times@@mass[[#]]&/@Select[pairs,Function[d,Not[AnyTrue[act,ContainsAll[#,d]&]]]]];
{q,s,b,m,Total[Total[mass[[#]]]&/@act]}];
stats=Table[(levels[[j+1]]-levels[[j]])stat[(levels[[j+1]]+levels[[j]])/2],{j,Length[levels]-1}];
{qt,ss,bb,miss,ee}=Total[stats];
gap=ks-bb;rhs=(Total[mass^2]+2 miss)/ks+Sqrt[ee/ks qt];
Print[{qt,ss,bb,miss,ee,gap,TrueQ[gap<=rhs],TrueQ[ss<=ks bb+Sqrt[ss qt]]}]];

Module[{a=1/27,b=1/26,k=1/12,prices={3/4,3/4,3/4},masks=Subsets[Range[3]],edges={{1,2},{2,3}},pos,u,l,g},
pos[x_]:=Max[0,x];u[S_]:=pos[Total[prices[[S]]]-1];l[S_]:=pos[Total[prices[[S]]]-2];
g[S_]:=Total[u[Intersection[S,#]]&/@edges];
Print[{1/26+3/68<k, a^2(1-b)/4-k^3/24>0,a^2(1-b)/4-k^3/24,And@@Table[l[S]<=g[S]<=u[S],{S,masks}],g[Range[3]],l[Range[3]]}]];
