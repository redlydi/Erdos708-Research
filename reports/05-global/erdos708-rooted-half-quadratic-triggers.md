# Stage 4.5: rooted-half quadratic trigger certificates and higher outside moments

30 November 2026. **Substage 4.5 and stage 4 remain OPEN.** Continuation of [exact-budget signed envelopes](erdos708-exact-budget-signed-envelope.md), at 0413cda77da8f80990c3fd65e4979591e55a37dc. We prove a new arbitrary-rank target minorant, optimize its quadratic coefficient by feasible reciprocal moments, derive source majorants requiring extra factors, and give explicit sufficient low-load regimes. All previous sieve/conditional transfer theorems are inputs, not independently re-audited. No inspection of the other repository or work on stage 5 or finite g(9),g(10).

## 1. A two-bin cost lemma

Let P be a finite label set ordered by nondecreasing costs x_i in (0,1], with ties broken arbitrarily. Write x(B)=sum x_i, W(B)=sum w_i, 0<=w_i<=1, and K={B:x(B)<=1}. First work at core zero: U(B)=(W(B)-1)_+, L(B)=(W(B)-2)_+.

**Lemma 1.** Each feasible B partitions into two groups G_1,G_2 such that for every nonempty D subset G_j, with i=max D in the cost order,
  2 x(D)-x_i <= 1.                                                    (1)
If |B|>=2 both groups can be nonempty.

Proof. Assign items in descending cost order to the bin of currently smaller total cost, using a fixed tie rule. Both bins receive an item if there are at least two. For the finally heavier bin G, at the instant of its last assignment the prior difference was nonpositive, so the resulting difference was at most the cost of the assigned item. Subsequent assignments to the other bin can only reduce the difference. Thus 2x(G)-x(B)<=max_{i in G} x_i. The lighter bin automatically satisfies 2x(G)<=x(B). For a nonempty D subset G, 2x(D)-max_D x<=2x(G)-max_G x: if a maximum is removed, the removed cost is at least that maximum, and if not removed the inequality is immediate. Since x(B)<=1, (1) follows. QED.

In particular, for a pivot i in either group, the set of preceding members of that group has cost at most (1-x_i)/2. This is a source-side fact; target masks need not be feasible.

## 2. A nonlinear feasible-monomial target minorant

For each pivot i and threshold 0<u<=w_i let F_i(u) consist of all inclusion-minimal sets D of predecessors of i with
  x(D)<=(1-x_i)/2,  W(D)+w_i>=1+u.
Minimality is among qualifying subsets; by downward closure this is equivalent to failure after deleting any one member. The family is an antichain, and its members are nonempty (u>0). All integrands below are piecewise constant with finitely many knots. Write y_D(B)=1_{D subset B} and N_i(u;B)=sum_{D in F_i(u)} y_D(B).

Choose any measurable alpha_i(u) in [0,1], constant on the threshold intervals if desired, and form
  H(B)=sum_i y_i(B) integral_0^{w_i} [2 alpha_i N_i - alpha_i^2 N_i^2] du.    (2)

**Theorem 2.** On every mask H<=U; all monomials are feasible, the constant is zero, and coefficients are bounded by 3^k in degree k>=1.

Proof. If no trigger is contained in B then the integrand is zero; otherwise 2v-v^2=1-(v-1)^2<=1. Thus the integrand is at most the indicator of at least one trigger, itself at most the indicator W(B intersect {j<i})+w_i>=1+u. Its integral is at most the increment of (W-1)_+ when adding pivot i to the preceding members of B. These increments telescope to U(B) on arbitrary targets. Every monomial is a pivot times one trigger or the union of two triggers; by the half residual budget its cost is at most x_i+2(1-x_i)/2=1. For a monomial E of size k, the pivot is its unique greatest label. The linear part contributes at most 2; at most 3^(k-1) ordered pairs of subsets have union E minus the pivot (each member can be in the first, second or both). Integration length is <=1. For k>=2 the bound 2+3^(k-1)<=3^k holds; for k=1 the coefficient is zero. QED.

This is a simultaneous global polynomial, not a sum of independent lower bounds on the same target hinge. Negative coefficients are essential. No target distribution or convex-order comparison has been assumed.

For reciprocal parameters r_i=1/p_i in arithmetic applications, put r(D)=prod_{i in D}r_i and let R be the linear functional R(y_D)=r(D) on feasible monomials. For each threshold define
  T_i=sum_{D in F_i} r(D union {i}),
  Q_i=sum_{D,E in F_i} r(D union E union {i}).
All summands correspond to feasible monomials, and Q_i>=T_i>=0. Choose alpha_i=T_i/Q_i when Q_i>0 and zero otherwise. Then exactly
  R(H)=sum_i integral T_i^2/Q_i du.                                    (3)
Zero denominators give zero summands. This is the optimum within the scalar quadratic family, not the unrestricted slice LP. The algebra is the second-moment union bound; the root half-budget constraint makes every intersection used by it arithmetically admissible.

## 3. Source majorants and extra-factor reserves

For a trigger root S={i} union D, define a=max_i w_i (zero-load case is trivial). Put
  ell(S)=max(1, floor((2-W(S))/a)+1).
For every feasible B with L(B)>0, any trigger root S contained in one of the groups of Lemma 1 has at least one label of B outside S, and W(B minus S)>2-W(S). Thus at least ell(S) labels are outside S.

**Theorem 3.** For each trigger choose k(S) to be either 1 or ell(S), and define
  V(B)=sum_i integral_0^{w_i} sum_{D in F_i(u)}
          sum_{F subset P minus S: |F|=k(S), x(S union F)<=1} y_{S union F}(B) du,
  S={i} union D.                                                      (4)
Then on K, L<=V. The polynomial V is nonnegative, feasible-monomial supported, and its degree-j coefficients are at most 2^j.

Proof. On a feasible B with positive L, use Lemma 1. For each group G the sum of its pivot increments equals (W(G)-1)_+. Whenever an increment at threshold u is counted, its preceding group members qualify within the pivot half-budget, and contain a minimal trigger D. Its S is contained in G, and the other group is nonempty since L>0 implies |B|>=3. The outside rank is at least ell(S) by the load bound, so the term for this S in (4) is at least one; all counted unions are subsets of feasible B. Summing over the distinct pivots in both groups gives V(B)>=(W(G_1)-1)_++(W(G_2)-1)_+ >= L(B). For L=0 nonnegativity suffices. For a monomial E, each possible root S subset E has its pivot uniquely determined, and F=E minus S is determined. Each root contributes at most one by the integration-length bound. There are at most 2^|E| roots. QED.

Optimize k separately for each root by minimizing
  J_k(S)=sum_{F disjoint S: |F|=k, x(S union F)<=1} r(F).
Let J(S)=min(J_1(S),J_ell(S)). Then
  R(V)=sum_i integral sum_{D in F_i} r(S) J(S) du.                      (5)
This retains all incompatible extra products as zeros; in particular J_1(S) is the compatible outside reciprocal mass, not the whole active mass. The explicit residual
  E=R(V)-R(H)                                                        (6)
is a sufficient upper bound after canonical transfer. It is not asserted to be necessary for the actual H to work. One may use the previous envelope whenever it is smaller.

## 4. Two sufficient low-load theorems, including arbitrarily small prices

Write K0slice=sum r_i, m_w=sum w_i r_i. For a nonempty trigger family whose members have size <=R0, the antichain property implies
  Q_i/T_i <= 1+2^R0 (exp(K0slice)-1) <= 2^R0 exp(K0slice).             (7)
Indeed fix D. For E different from D, E minus D is nonempty. For any nonempty outside set F=E minus D there are at most 2^|D| choices of E intersect D, and r(D union E)/r(D)=r(F). Sum all such F, bounded by prod(1+r_j)-1<=exp(K0slice)-1. Diagonal terms give 1. Average with weights r(S).

**Corollary 4 (small reciprocal mass).** If all positive prices are >=delta>0 (delete zero prices), R0=ceil(1/delta) suffices because every proper deletion from a minimal D fails a threshold <=1. If
  K0slice [1+2^R0 (exp(K0slice)-1)] <= 1,                              (8)
then E<=0: use J_1<=K0slice and (7). This is a sufficient small external reciprocal mass condition. It is not a consequence of the global mean bound (13) of the preceding report.

**Corollary 5 (comparable prices, uniform in rank and price floor).** Suppose every positive normalized price is in [a0,2a0] for some a0>0. If
  m_w <= 1/512,                                                      (9)
then E<=0. This threshold is absolute, including when a0 tends to zero.

Proof. Write K=K0slice<=m_w/a0. If a0<=1/8, each minimal D has size <=R0=ceil(1/a0), and W(S)<1+u+max w<=1+4a0, by deleting any member of D. The outside rank ell(S) exceeds (1-4a0)/(2a0)>=1/(4a0). Hence R0<=5 ell(S), K<=4m_w ell(S). The elementary symmetric bound J_ell<=K^ell/ell!<=(eK/ell)^ell follows from ell! >=(ell/e)^ell. Combining with (7),
  J_ell(S) (Q_i/T_i)
    <= [128 e m_w exp(4m_w)]^ell <= 1.
For the last inequality use e<3, exp(4/512)<=1/(1-4/512), giving a strict rational upper bound <1. Thus each source root's majorant factor is <=T_i/Q_i. If a0>1/8, R0<=8 and K<=1/64. Now
  K[1+2^R0(exp K-1)] <= (1/64)(1+256/63)<1.
Apply (8). This proves the claim without any dependence of the coefficient norm on a0 or the rank. QED.

The constant 1/512 is deliberately conservative, not optimized. These statements concern the normalized macroscopic slice and do not assert that every fixed-gap witness lies in such a slice.

## 5. Conditional exact-budget transfer and the full source slack

Use the notation of the preceding report: cheap profile A, residual budget r_A=1-x(A), core t_A, disjoint conditional canonical measures mu_{h,A}, reciprocal profile factor theta_h pi_C(A). If r_A=0, no positive-cost label is compatible and the slice is trivial. Otherwise rescale compatible expensive costs by r_A, omitting individually incompatible labels. On feasible rows all labels are compatible. For t<1 put d=1-t, u_i=min(w_i/d,1), b_i=(w_i-d)_+. The exact earlier identities give
  U_t=sum_i b_i y_i + d U(u),
  L_t<=sum_i b_i y_i + d L(u)
on compatible masks (for other target labels use monotonicity). Choose H_t=sum b_i y_i+d H(u), with H from (2). Then L_t-H_t<=d(V-H) on feasible rows. The coefficient base of H_t is 3, and dV and dH have the uniform bases 2 and 3. For t>=1 use the previous exact linear slice certificate, with residual <=-min(1,t-1).

Apply Theorem 2 of the preceding report (aggregate decorrelation) to V and H, including selection of a different polynomial in each profile. Its uniformity permits the sign and profile choices here. With the previous envelope R_A of equation (11), select whichever bound is smaller, and set
  B_{h,A}=min(R_A, d E_{h,A}) for t_A<1,
  B_{h,A}=-min(1,t_A-1) for t_A>=1,
zero for infeasible cheap profiles. It follows using equation (5) of that report that
  Phi_Aoriginal(Z) <= 2n-S_Aoriginal
       +sum_{h,A} theta_h pi_C(A) B_{h,A} + error.                    (10)
The corresponding conditional sum is at most the displayed average plus transfer error, before subtracting the original full slack. There is only one chosen target minorant in each profile.

Parameter order: fix the gap epsilon, density lower bound rho0, bounded reciprocal mass K0, and desired error delta M. Fix xi for the older quadratic envelope; its test scaling is then fixed. New H and V have bases <=3 independently of the size and number of trigger families, so the exact-budget lift uses base max(7,6)=7. Choose cheap cutoff b sufficiently small for the uniform boundary tax (including the old test scaling), then sieve cutoff c sufficiently small, then M sufficiently large. Error <=delta M in these successive choices. The threshold selection alpha depends on product moments but never changes the uniform norm. No extra rank cutoff is needed. This uses all prior transfer estimates as inputs.

In particular, if every unsaturated slice satisfies (8) or (9), all B_{h,A}<=0, and the desired compensation follows with arbitrarily small relative error at fixed density. More generally (10) directly excludes every fixed-gap witness for which the displayed signed average is <= S_Aoriginal plus error smaller than the fixed gap. It is a new explicit sufficient moment test, not a universal proof.

## 6. A direct additional necessary arithmetic constraint

Return to original capped prime-power loads X_p(v)=min(z_p v_p(v),1) with level increments a_{p,j}>=0; use m_p, m0, Lambda from the preceding report. For any v, independent thinning of the *numbers* X_p(v) into Bernoulli indicators (no independence assumed for divisibility), Jensen, and (r-2)_+<=binom(r,3) imply
  (Z(v)-2)_+ <= sum_{p<q<r} X_p(v) X_q(v) X_r(v).
For a fixed-gap witness gamma=(epsilon n+S_A)/M, the exact slack identity and nonnegative target penalty give
  gamma <= E_J (Z-2)_+ <= T3,
  T3=sum_{p<q<r} sum_{j,k,l: p^j q^k r^l<=M}
                 a_{p,j} a_{q,k} a_{r,l}/(p^j q^k r^l).             (11)
The second inequality is simply floor divisor counting in J=[1,M]. No asymptotic or shift assumption is needed.

If lambda_{pq}=sum_{j,k:p^j q^k>M} a_{p,j}a_{q,k}/(p^j q^k), so Lambda=2 sum lambda_{pq}, then
  T3 <= e_3((m_p)_p)
       -(1/3) sum_{p<q} lambda_{pq}(m0-m_p-m_q)
       <= m0^3/6.                                                    (12)
Indeed every incompatible pair extends only to incompatible triples, and any triple is counted at most three times. This combines the full slack with higher moments and incompatible pair mass; it gives a lower bound m0>=(6 gamma)^(1/3), in addition to the upper bound (13) and variance restriction (14) of the prior report. It does not force the comparable-price hypothesis or close the remaining gap.

## 7. Exact obstruction to deriving the sufficient envelope from (13)-(14)

Consider active primes in (M^(1/100), M^(exp(6/5)/100)] with constant first price 3/4, zero elsewhere. The upper exponent is <0.034 (or use the elementary weaker bound <0.04). Mertens gives reciprocal mass K->6/5, and squared reciprocal sum ->0. Capped higher powers have negligible canonical mass, and all products of two contributing prime powers (exponents at most 2 per base) are <M; hence Lambda=0. Thus m->9/10, v0->27/40. All needed low-rank moment products are bounded away from M in exponent.

Take Aoriginal={v in J:Z(v)>2}, adjoining M if necessary, so S_A<=2 and n/M has a positive lower bound: canonical rank r<=100, E binom(r,3)->(6/5)^3/6>0 by floor counts, and rank>=3 implies Z>2. Also n/M<=m/2+o(1). Set epsilon=1/100, so gamma<=1/100 eventually and is bounded below by a fixed positive number. These data satisfy necessary constraints (13)-(14) with strict margins: 4[(1+1/100)(9/10)-1+(1/100)^2]<0 and v0>0. They need not be witnesses; in particular take I=J.

Choose the cheap cutoff below the band, so the normalized unsaturated core has t=0. Each minimal trigger has one predecessor for 0<u<=1/2, or two predecessors for 1/2<u<=3/4 (where available), since all such products fit the half-budget for sufficiently small sieve cutoff. Its root S has weight 3/2 or 9/4, so ell(S)=1 in either case. All outside single extensions are compatible, and J(S)=K-o(1) uniformly. Meanwhile T_i^2/Q_i<=T_i. Therefore E>= (1/5-o(1)) sum_i integral T_i du, with the latter bounded below by (1/2)e_2((r_p)) -> (1/2)(6/5)^2/2 >0. The earlier envelope R_A also has a strictly positive limiting value: its feasible triple term is positive and sqrt((m-2)^2+v0)>m. Consequently neither (6) nor its minimum with that old envelope is forced nonpositive by (13)-(14), even with S_A/M->0 and on genuine prime sets. The additional condition (11) also holds for these chosen data: gamma<=0.01 while T3->(3/4)^3(6/5)^3/6>0.01.

This is an obstruction to inferring the *sufficient majorant test* from these scalar constraints, not a counterexample to the actual optimized H, the universal moment inequality, or a genuine fixed-gap witness. In particular no claim is made that every admissible moment certificate fails here. The higher source majorant can overcount multiple triggers even on modest rank profiles. A sharper joint treatment of overlapping trigger roots, or another independent arithmetic constraint, is still required.

## 8. Verification and literature

Python standard-library exact Fraction checks on two six-label complexes (64 target masks each, 57 and 64 feasible masks) test the target bound, source majorant, all feasible supports, degree bounds, two-bin property, and equality of the optimized reciprocal objective. Both pass. Wolfram separately checks 2v-v^2<=1 and the rational inequalities for the uniform threshold and obstruction. These finite checks supplement, not replace, the proofs; no large enumeration was undertaken.

Undermind located J. Yang, F. Alajaji, G. Takahara, *Lower Bounds on the Probability of a Finite Union of Events*, https://doi.org/10.1137/15M100866X and *On bounding the union probability using partial weighted information*, https://doi.org/10.1016/J.SPL.2016.04.017. Metadata/abstracts confirm relevance of second-moment union optimization; neither provides a ready-made result for the present cost-constrained, signed arithmetic comparison. No full-text or priority claim. All proofs here are self-contained apart from the stated earlier arithmetic transfer and standard Mertens estimates.

| Result | Status |
|---|---|
| Two-bin rooted-half partition | PROVED |
| Global quadratic trigger minorant, norm 3^k | PROVED |
| Higher outside-factor source majorant, norm 2^k | PROVED |
| Explicit low mass and comparable low mean regimes | PROVED |
| Conditional combined envelope (10) | PROVED using earlier transfer |
| Fixed-gap third-moment restriction (11)-(12) | PROVED |
| Scalar constraints imply sufficient envelope | REFUTED (not an actual fixed-gap witness) |
| Universal compensation, substage 4.5 | OPEN |
