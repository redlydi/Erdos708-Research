# Stage 4.5: exact-budget conditional lifting and signed moment envelopes

30 November 2026. **Substage 4.5 and stage 4 remain OPEN.** Continuation of [laminar duality and conditional lifting](erdos708-laminar-dual-conditional-lifting.md), at 23121a3b2d846266c07c86c2e25a0a6fd9115ad5. We strengthen Theorem 5 of that report: exact residual budgets instead of a common rank reserve, no rank truncation, and a single boundary correction with an explicit linear-in-cutoff canonical cost. We prove aggregate arithmetic decorrelation of the conditional polynomial objectives, a signed envelope using one certificate per slice and saturated-core reserves, and a necessary mean/variance condition for every fixed-gap witness using its full source-selection slack. An arithmetic example disproves a tempting independent convex-order comparison. The universal inequality on the remaining nonlinear macroscopic optima has NOT been proved. Previous sieve transfer estimates are inputs, not independently re-audited here. No inspection of the independent repository, no stage-5 or finite g(9),g(10) work.

## 1. Setup and conventions

Let P be a finite label set, costs x_i in (0,1], prices w_i in [0,1], x(D)=sum_D x_i, W(D)=sum_D w_i, and K={D:x(D)<=1}. Write U_s(B)=(s+W(B)-1)_+, L_s(B)=(s+W(B)-2)_+, with initial core 0<=s<1. A feasible polynomial uses only monomials y_D(B)=1_{D subset B} with D in K. The target constraint is G<=U_s on every mask, including arbitrarily large infeasible masks.

The earlier exact conditional lifting reserved a common budget Rb for cheap labels of cost <=b and used a correction on cheap rank >=R. We now allow the residual budget to depend on the exact cheap mask and truncate in *cost*, not rank. We also allow a bounded negative constant. This is safe in the arithmetic transfer because its modulus is 1 and the exact-core bank count for that modulus is among the earlier two-sided sieve estimates. A negative constant is never added as an independent extra payment: it is part of the one polynomial being compared to the target hinge.

Split P=C disjoint union Q, where each i in C has cost <=b, 0<b<1. For a cheap mask A with x(A)<=1 define r_A=1-x(A), t_A=s+W(A), K_A={E subset Q:x(E)<=r_A}. Let H_A be a polynomial on K_A, with coefficients h_{A,E}, such that
 |h_{A,empty}|<=1+|A|,  |h_{A,E}|<=C1^|E| (E nonempty), C1>=1.
For the target-minorant conclusion assume H_A(B')<=(t_A+W(B')-1)_+ for all B' subset Q. No pointwise lower bound is required. Extend h_{A,E}=0 for E outside K_A. Set H_A=0 for x(A)>1. In particular H_empty has constant of magnitude at most one. These hypotheses include the previous slices with constant (t_A-1)_+, and also allow the useful linear minorant of negative constant t_A-1 when t_A<1.

## 2. Exact-budget interpolation with a single boundary correction

For D subset C and E subset Q with x(D)+x(E)<=1 define
 f_{D,E}=sum_{A subset D} (-1)^(|D|-|A|) h_{A,E}.
For other D,E set f_{D,E}=0. Form
 F(B)=sum_{D subset B intersect C, E subset B intersect Q} f_{D,E},
 T(B)=sum_{D subset B intersect C, E subset B intersect Q:
                 1-b<x(D)+x(E)<=1} 4^|D| C1^|E|,
 G=F-T.                                                              (1)

**Theorem 1 (exact-budget lift).** For every B,
 |F(B)-H_{B intersect C}(B intersect Q)|<=T(B).                      (2)
If B is feasible the difference in (2) is exactly zero. In particular G<=U_s on every mask under the target hypotheses. G is feasible, |[y_empty]G|<=1, and for nonempty J its coefficient satisfies
 |[y_J]G|<=C2^|J|,  C2=max(7,2C1).                                  (3)
No bound on rank, number of cheap profiles, or number of labels is used.

Proof. For E nonempty, |f_{D,E}|<=2^|D| C1^|E|. For E empty and |D|=d>=1 the bound is (d+2)2^(d-1)<=3^d, by summing 1+|A| over A subset D. For D=E=empty the bound is one. Thus in all cases |f_{D,E}|<=3^|D| C1^|E|.

Fix B and a feasible E subset B intersect Q. Put A0=B intersect C and R_E=1-x(E). If x(A0)<=R_E, all D subset A0 occur and ordinary Boolean inversion gives sum_D f_{D,E}=h_{A0,E}. Otherwise h_{A0,E}=0. Every cheap subset D of A0 of cost <=R_E can be extended inside A0 to a maximal such subset D'. Because x(A0)>R_E, D' is proper and some omitted cheap label could not be adjoined. Its cost is <=b, so x(D')>R_E-b. Consequently
 |sum_{D subset A0:x(D)<=R_E} f_{D,E}|
 <=C1^|E| sum_{maximal D'} sum_{D subset D'}3^|D|
 = C1^|E| sum_{maximal D'}4^|D'|.
The last quantity is covered by the E part of T. Infeasible E contribute nothing on either side. Summing proves (2). On feasible B the first case applies to every E. If A0 itself is infeasible H_A0=0, also <=U_s. Otherwise the assumed slice upper bound is exactly U_s(B). Subtracting T thus proves the target inequality.

For d>=1, 3^d+4^d<=7^d; for d=0 and e>=1, 2C1^e<=(2C1)^e. The empty monomial is not in T since b<1. These give (3). QED.

The absolute comparison (2) does not use the target hypotheses: it applies to any bounded-coefficient family, including signed test functions used for arithmetic decorrelation. Unlike the prior common-reserve construction, it preserves the chosen slice exactly at every feasible B before subtracting the boundary tax. There is no Rb loss or tail term associated with cheap-rank truncation.

## 3. Uniform arithmetic bound for the boundary

Use the prior dense canonical setup: fixed positive density rho>=rho0, bounded reciprocal active mass K0, Ucut=M^c, eta=sqrt(c), exact smooth cores h<=M^(eta/2), unsaturated prices s_h<1, externally squarefree canonical rows with active external product <=M^(1-eta), label costs x_p=log p/((1-eta)log M). The active external set P has sum_{p in P}1/p<=K0. Let mu_h count those retained canonical rows on their feasible external masks. Define theta_h=M V_U/h with V_U=prod_{p<=Ucut}(1-1/p); sum_h theta_h<=M. The sets of rows for distinct h are disjoint. All bounds below use the original canonical interval J=[1,M], not an independent model of divisibility on a shifted interval.

Let C_T=max(4,C1). For each boundary monomial J its coefficient in T is <=C_T^|J|. Put
 B(C_T,K0)=C_T(1+C_T K0)exp(C_T K0).
Then
 sum_h mu_h T_h <= M B(C_T,K0) b/(1-b)+o_c(M),                       (4)
uniformly over the cheap/expensive partition and the families of slices. This also bounds M times the independent reciprocal expectation of T (see below).

Proof. Floor divisor counts give sum_h m_mu_h(D)<=M/prod_{p in D}p. In a boundary subset D of size k choose its largest prime p. Its cost is >=(1-b)/k. Fix the other k-1 distinct primes. The admissible logarithmic interval for p has width at most b, and after clipping has lower endpoint >=(1-b)/k in normalized cost. Mertens' estimate for reciprocal primes therefore bounds its reciprocal mass by
 log(1+kb/(1-b))+o_c(1)<=kb/(1-b)+o_c(1).
The error is uniform over the endpoints after clipping at the external cutoff M^c (or the interval is empty); for fixed c the usual Mertens asymptotic is uniform on [M^c,M]. Sum the other reciprocal products using K0^(k-1)/(k-1)!. Sum over k>=1, with the factor C_T^k. The main sum is exactly B(C_T,K0)b/(1-b); the uniform Mertens error sums to o_c(1) times C_T exp(C_T K0). The same proof applies to the reciprocal expectation, since each independent monomial has exactly the reciprocal product mean. QED.

For each h let mu_{h,A} be the conditional counting measure on the exact cheap mask A of mu_h, with no cheap-rank cutoff. Its expensive masks belong to K_A. The signed transfer of the earlier reports, applied to G with base (3), gives
 Phi_Aoriginal(Z) <= 2n-S_Aoriginal+
  sum_{h,A} mu_{h,A}(L_{t_A}-H_{h,A})
  +M B(C_T,K0)b/(1-b)+e_{K0,C2}(c)M+o_c(M).                        (5)
Here A in the sum denotes the cheap profile, not the original selected set Aoriginal. The original source slack is
 S_Aoriginal=sum_{a in Aoriginal}(2-Z(a))_+
             +sum_{a in J minus Aoriginal}(Z(a)-2)_+.
It is subtracted once. The proof of (5) uses exact equality F=H_A on feasible rows, (4), and the previous signed exact-core bank transfer; constant moduli are handled by the same bank estimate for d=1. On excluded canonical rows use the earlier uniform exponential-rank tail and boundary counts to control negative values. Saturated initial smooth cores are handled by their separate earlier linear payment. No additional use of the target penalty is made.

For fixed K0,C1 and desired delta, choose b sufficiently small so (4) <=delta M, then c sufficiently small for the earlier transfer error, then M large. This is a genuine parameter order, independent of the number of cheap profiles. It does NOT allow choosing an arbitrary coefficient base C1(b) after b if B(C_T(b),K0)b fails to tend to zero.

## 4. Aggregate conditional arithmetic decorrelation

Introduce a purely auxiliary independent Bernoulli mask on P, with inclusion probabilities m_p=1/p. Write pi_C(A) for its exact cheap-mask law and E_Q for its independent expensive expectation. We do NOT assert that the actual source/target mask is independent. For a polynomial P0 with feasible monomials and bounded exponential coefficient base, its independent expectation is precisely sum_D [y_D]P0/prod_D p.

**Theorem 2.** For any family of tests H_{h,A} satisfying the coefficient bounds of section 1 (the target inequalities are unnecessary),
 sum_{h,A} |mu_{h,A} H_{h,A} - theta_h pi_C(A) E_Q H_{h,A}|
 <=M B(C_T,K0)b/(1-b)+e_{K0,C_F}(c)M+o_c(M),                       (6)
where C_F=max(3,C1) suffices for the raw F coefficient bound; the tests are zero on infeasible cheap masks. In particular the error does not multiply the number of cores or exact cheap masks. This is a weighted aggregate comparison of conditional polynomial objectives, not a pointwise relative error for rare profiles.

Proof. By the previous two-sided exact-core sieve comparison, for any such raw F_h,
 sum_h |mu_h F_h - theta_h E_ind F_h|
 <=e_{K0,C_F}(c)M+o_c(M).
Indeed on the unrestricted exact-core canonical bank each feasible monomial has relative error e(c)+o_c(1), and the reciprocal coefficient sum is <=exp(C_F K0) (including the bounded constant). Restricting to retained rows costs the previous rank-tail and cost-boundary errors, also for signed F_h; its absolute value on rank r is <=(1+C_F)^r. On the retained masks F_h equals H_{h,A}. On auxiliary independent masks (2) compares F_h to H_{h,A}; its mean error summed with theta_h is bounded by (4). This proves the assertion first for the signed sum without absolute values. Now multiply each H_{h,A} by the sign of the individual difference in (6) (zero sign allowed). The coefficient and support bounds still hold, and the same estimates are uniform. The resulting signed sum is exactly the left side of (6). QED.

The result also applies to the source objective itself. On K_A let J_A be the feasible-monomial interpolation of L_{t_A} (not assumed to be a target minorant). Its constant is (t_A-2)_+<=|A| and its nonempty coefficients have magnitude <=3^|E|: subtract its constant before inversion, and use 0<=L_{t_A}(D)-L_{t_A}(empty)<=|D|. Thus (6) gives
 sum_{h,A} |mu_{h,A} L_{t_A} - theta_h pi_C(A) E_Q J_A|
 <=M B(4,K0)b/(1-b)+e_{K0,3}(c)M+o_c(M).                           (7)
On feasible expensive masks J_A equals the actual hinge, but on infeasible masks it is a signed interpolation; it must not be replaced by the true hinge there.

Equations (6)-(7) justify optimizing the mean of a bounded-norm conditional minorant using the reciprocal product functional, rather than a separate empirical conditional arithmetic measure for each h,A. They are an analytical uniform decorrelation result obtained by explicit boundary compensation. They do not prove the desired universal lower bound for that optimized functional. Taking an infimum or supremum over tests is legitimate with a fixed base because the estimates are uniform; exchanging a growing base with the limit is not justified.

## 5. A joint signed envelope, including saturated reserves

This section gives an explicit unconditional upper bound on the conditional signed sum in (5), using a single selection of certificates, not separate payments of the same penalty. It is not a universal vanishing bound.

For each feasible A let Q_A={q in Q:x_q<=r_A}, and define
 m_A=sum_{q in Q_A} w_q/p_q, v_A=sum_{q in Q_A} w_q^2/p_q
(where p_q=q for prime labels). Let t=t_A.
For t<1 put d=1-t, u_q=min(w_q/d,1), and b_q=(w_q-d)_+. Two available slice minorants are
 H^lin_A(B')=t-1+sum_{q in B' intersect Q_A} w_q,
 H^sing_A(B')=sum_{q in B' intersect Q_A} b_q.
The first is below U_t by monotonicity and the definition of the hinge, including on empty masks. The second follows from the earlier exact core normalization. Both have coefficient base 1 and constant magnitude <=1. Their support is K_A. On a feasible slice write Y=t+W(B') (all its labels are compatible). The linear deficit is
 L_t-H^lin_A=1-min(Y,2)=(|Y-2|-Y)/2.                                (8)
The singleton deficit is at most
 d (sum_{q in B'}u_q-2)_+ <= d sum_{q<r<z in B'} u_q u_r u_z.         (9)
The last inequality follows by independently thinning the labels with probabilities u: Jensen gives the hinge at the mean <=the mean of (N-2)_+, which is <=E binom(N,3). Thus define the explicit weighted feasible-triple bound
 C_A=d sum_{q<r<z, {q,r,z} in K_A} u_q u_r u_z/(p_q p_r p_z).
This is a weighted bound, not an unweighted count of macro rank.

For t<1 define
 f(t,m,v)=[sqrt((t+m-2)^2+v)-(t+m)]/2.
Fix xi>0 and let a_A=max(xi,sqrt((t+m_A-2)^2+v_A)). On feasible masks, (8) is bounded by the quadratic
 [(Y-2)^2/a_A+a_A]/4-Y/2.                                           (10)
This follows from 2a_A |Y-2| <= (Y-2)^2+a_A^2. The truncated feasible polynomial of (10) has independent reciprocal expectation <= f(t,m_A,v_A)+xi/4, because its second moment of W is
 sum_q w_q^2/p_q +2 sum_{q<r:{q,r} in K_A} w_q w_r/(p_q p_r)
 <=m_A^2+v_A.
For a=sqrt(X) the scalar bound is exact; replacing a by max(xi,sqrt(X)) increases (X/a+a)/4 by at most xi/4. The coefficients of (10) on constants, singles and pairs are O_{K0,xi}(1), since t<1 and m_A,v_A<=K0. To apply (6), divide the whole polynomial by a fixed constant D(K0,xi)>=1 bounding these coefficients, use base 1, then multiply the error by D. This avoids any dependence on b or the rank. Formula (9) is already a supported polynomial majorant on feasible masks.

Select H^sing_A if C_A<=f(t,m_A,v_A)+xi/4 and H^lin_A otherwise. On t>=1 select the linear upper hinge H^lin_A on compatible labels; it is exact U_t on feasible slices and
 L_t-H^lin_A<=-min(1,t-1).
Here its constant t-1<=|A|, so the same bounded-constant lift applies. Define
 R_A= min(C_A,f(t,m_A,v_A)+xi/4) if t<1,
 R_A= -min(1,t-1) if t>=1.
Set R_A=0 on infeasible cheap A. Applying (6) to the selected source majorants (9), (10), or the saturated constant gives the unconditional joint signed estimate
 sum_{h,A} mu_{h,A}(L_{t_A}-H_{h,A})
 <=sum_h theta_h E_{pi_C} R_A
     +O_{K0,xi}(b/(1-b)) M+e_{K0,xi}(c)M+o_c(M).                    (11)
All choices are made separately in disjoint exact cheap profiles, but the selected family is lifted to ONE target minorant by Theorem 1. There is no double use of the target hinge. Negative terms in R_A are retained in the sum rather than clipped away. In particular the linear branch pays the whole mean excess with a nonnegative reserve whenever t+m_A>=1+v_A/4 (up to xi/4); the saturated branch also gives an explicit negative reserve. A full fixed-gap exclusion would follow if the expectation in (11) were bounded by S_Aoriginal plus arbitrarily small error; this has not been shown.

Parameter order for this explicit bound: fix K0 and desired error; choose xi first; fix the bounded polynomial test scaling D(K0,xi), and choose b small depending on that scaling and the boundary constants; then choose c small for the prior arithmetic transfer; finally M large. The actual chosen slice certificates have base 1, so the lifted base is 7 for every xi and b. The majorant test scaling affects the error constant, not the certificate norm. This addresses circularity for (11), not for an unknown stronger family of slice optima.

The envelope can still have positive terms when t=0, m_A small and compatible triples exist. For example if all prices are 4/5 and the macro support has small fixed reciprocal mass, both the weighted triple estimate and the quadratic linear deficit may be positive even though a nonlinear uniform certificate exists. Thus (11) does not eliminate the universal residual.

## 6. A global inverse bound on every fixed-gap witness

This argument works directly with capped prime-power loads, before any small/large split, and retains the entire source slack. For p<=M let z_{p,j}=min(j z_p,1), z_{p,0}=0, and a_{p,j}=z_{p,j}-z_{p,j-1}>=0 with sum_j a_{p,j}<=1. Thus
 Z(v)=sum_{p,j}a_{p,j}1_{p^j divides v}.
Let e=pi(M)/M, m=E_J Z and m0=sum_{p,j}a_{p,j}/p^j. Floor counts imply 0<=m0-m<=e and |E_I Z-E_J Z|<=e uniformly over positive length-M shifts. For distinct primes use the upper floor bound on each product p^j q^k; since each base load is <=1,
 Var_J Z <=m+m0^2-m^2<=m+2me+e^2.                                 (12)
No assumption about target correlations is needed.

Suppose Phi_Aoriginal(Z)>=(2+epsilon)n. Put gamma=(epsilon n+S_Aoriginal)/M and gamma'=gamma-e. The identity defining the full S_Aoriginal gives
 epsilon n+S_Aoriginal <=sum_J (Z-2)_+-sum_I (Z-1)_+
 <= M-sum_J min(Z,2)+eM.
Consequently E_J min(Z,2)<=1-gamma'. On the other hand
 E_J min(Z,2)=(m+2-E_J|Z-2|)/2
 >=(m+2-sqrt((m-2)^2+Var_J Z))/2.
For fixed positive density, gamma'>0 eventually, and gamma'<=1 necessarily. Squaring the resulting nonnegative inequality yields
 4[(1+gamma')m-1+gamma'^2]<=Var_J Z.
Combining with (12),
 **m <= [4(1-gamma'^2)+e^2]/[3+4gamma'-2e].**                        (13)
In particular m is uniformly bounded even before invoking a previous mean-bound theorem, and
 m <=4(1-gamma^2)/(3+4gamma)+o(1).
At fixed epsilon and rho>=rho0 this separates the mean strictly below 4/3 by a positive constant. The conclusion uses the original slack once, in the necessary cap inequality. It is not an assumption that all optimizers attain this bound with equality.

There is a stronger incompatibility version. Define m_p=sum_j a_{p,j}/p^j, s_p=sum_j(z_{p,j}^2-z_{p,j-1}^2)/p^j and v0=sum_p(s_p-m_p^2). These are the means and variances in the independent geometric valuation model, used only to compute a source moment upper bound. Define
 Lambda=2 sum_{p<q} sum_{j,k:p^j q^k>M} a_{p,j}a_{q,k}/(p^j q^k).
The incompatible products never occur in J, while all other cross moments have the upper floor bound. Therefore
 Var_J Z<=v0-Lambda+2me+e^2,
 and any fixed-gap witness obeys
 4[(1+gamma')m-1+gamma'^2] <= v0-Lambda+2me+e^2.                     (14)
For external squarefree macroscopic loads Lambda includes the weighted reciprocal pairs whose product exceeds M. Thus high mean and high incompatible reciprocal pair mass cannot both hold in a fixed-gap witness. This is a direct analytic necessary condition on the original witness, independent of the conditional slice LP. It does not show that the small-mean regime is impossible.

## 7. A real arithmetic obstruction to independent convex order

It is important not to infer from (6) that the canonical load is dominated in convex order by the independent Bernoulli load. The feasible interpolation J_A in (7) is necessary. A finite example is four labels of cost 3/10, price 4/5 and reciprocal parameter m_i=1/10. Give each feasible subset B the Möbius mass sum_{E superset B, |E|<=3}(-1)^(|E|-|B|) prod_{i in E}m_i; give the infeasible full set zero mass. These masses are nonnegative, sum to one, and match the independent inclusion moments of orders <=3. The canonical-style expected L is 1/625, the independent expected L is 39/25000, strictly smaller by 1/25000. This does not refute (M), as the comparison here uses L on both laws, not U on the target.

The phenomenon persists for genuine prime sets. Fix kappa=1/1000, and take P to be all primes in
 (M^(7/25), M^((7/25)exp(kappa))].
Give each price 4/5 and all other prices zero. Both endpoints lie strictly between 1/4 and 1/3, and the upper endpoint times three is <1. Mertens gives reciprocal mass tending to kappa and maximal reciprocal atom tending to zero. Canonical distinct active rank is <=3; all triple products are bounded away from M in exponent. Floor counts thus give E_J L(W) -> (2/5) kappa^3/6. The actual capped powers agree up to o(M) exceptional rows, by sum_{p in P}1/p^2, with bounded rank.

In the auxiliary independent model, the inclusion-exclusion expansion of f(r)=(4r/5-2)_+ has rank coefficients c_j=sum_{i<=j}(-1)^(j-i)binom(j,i)f(i). They vanish for j<=2, c_3=2/5 and c_4=-2/5; |c_j|<=j 2^(j-1) follows from 0<=f(i)<=i. Dominated convergence using the reciprocal elementary symmetric sums proves that the independent expectation tends to sum_{j>=3} c_j kappa^j/j!. Its difference from the canonical expectation is negative, since
 (2/5) kappa^4/24 >
 sum_{j>=5} j 2^(j-1) kappa^j/j!
 <= kappa (2kappa)^4/[24(1-2kappa/5)].
The last strict inequality is an elementary rational check for kappa=1/1000. Thus the raw independent convex-order shortcut is false even at the canonical arithmetic level. This small-mass prime band is not a fixed-gap counterexample to coefficient two. In particular the example is already inside a uniform-rank-three class for which a nonlinear certificate is available. The obstruction concerns a proposed method of estimating the conditional mean, not the existence of the sought certificates.

## 8. Literature, verification and status

Undermind located R. Arratia, F. Kochman and V. Miller, *Extensions of Billingsley's Theorem via Multi-Intensities*, https://arxiv.org/abs/1401.1555. The retrieved full-text analysis identifies the unmarked multi-intensity box limit in Section 4, equation (21): on disjoint fixed log-size intervals with sum of upper endpoints <1, the mixed count moments converge to the product integrals dx/x. It does not supply arbitrary marked active-subset exact-profile conditioning or a weighted hinge comparison. The elementary floor and Mertens estimates here suffice for the example in section 7; (6) instead uses the previous exact-core fundamental-lemma estimates and the new explicit boundary correction. Related harmonic-sample attenuated PD work, *Attenuated Poisson Dirichlet approximations for divisibility configurations*, https://arxiv.org/abs/2606.30349, was found through metadata/abstract only; its sample differs from uniform J and it is not used as a proof input. No literature priority or exhaustive search claim.

Wolfram exact tests check variable-budget interpolation on 64 target masks and 52 feasible masks (zero failures, including the coefficient bound); negative-constant lifting on 32 target masks (zero absolute-comparison and upper-bound failures); the weighted triple inequality on 625 rational price vectors; the finite convex-order obstruction and the strict rational tail inequality; and the scalar variance and boundary-sum algebra. Symbolic undefined-global-name warnings on three evaluations are preserved; an unrelated simplification in the third evaluation reused the local list named x, so a separate fresh-symbol evaluation checked that scalar identity correctly. All finite checks are supplements to the analytic proofs. No large enumeration, no full independent audit of the earlier sieve chain.

| Claim | Status |
|---|---|
| Variable-budget exact conditional interpolation and single boundary correction | PROVED |
| Uniform norm max(7,2C1), without rank reserve | PROVED |
| Explicit linear cutoff boundary cost | PROVED using Mertens |
| Aggregate conditional arithmetic decorrelation for bounded polynomials | PROVED using earlier sieve transfer |
| Joint weighted-triple/linear signed envelope with saturated reserves | PROVED using earlier transfer |
| Mean/variance and incompatible-pair necessary condition for fixed gap | PROVED directly |
| Raw independent convex-order comparison | REFUTED on genuine arithmetic data |
| Universal control of nonlinear conditional optima by S_A+o(n) | OPEN |
| Substage 4.5 and stage 4 | OPEN |

The exact-budget lift eliminates the common Rb reserve and cheap-rank truncation as a limitation. The remaining substantive requirement is a nonlinear macro minorant with sufficient product-functional mean, or a different universal estimate. The explicit envelope (11) and necessary constraints (13)-(14) do not yet imply that bound for every fixed-gap witness. Previous materials preserved; no independent repository, stage 5, g(9), or g(10) work.
