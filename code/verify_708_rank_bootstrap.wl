Assuming[r>0,{FullSimplify[Sum[1/(2^j r),{j,0,Infinity}]],FullSimplify[Sum[1/(2^j r)^8,{j,0,Infinity}]],Resolve[ForAll[{x,d,r},Implies[0<d<=1&&r>=8/d&&x>2+d,x-3/r>2+d/2]],Reals]}]
