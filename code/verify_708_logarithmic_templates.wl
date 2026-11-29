(* Exact finite checks accompanying the logarithmic template report.
   These checks are NOT an asymptotic proof. *)
Module[{a=63/500,b=1/10,w=4/25,v=11/100,sets,pref,checks},
 sets=Subsets[Range[6]];
 pref[s_,k_]:=Take[s,UpTo[k]];
 checks=And@@Flatten[Table[
   If[Length[s]>=k,Length[Select[sets,Length[#]==k&&#==pref[s,k]&]]==1,True],
   {s,sets},{k,0,6}]];
 {6a+b+a<1,6w+v>1,w<=a/(1-2a),v<=b/(1-2b),w<1/6,v<1/9,
  And@@Flatten[Table[Binomial[k,m]<=2^k,{k,0,30},{m,0,k}]],
  checks,Resolve[ForAll[{x},Implies[0<=x<=50/351,x/(1-2x)<=50/251]],Reals]}
]
