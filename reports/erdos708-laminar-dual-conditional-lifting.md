# Stage 4.5: laminar hyperforest duality, signed obstruction and bounded-norm conditional lifting

30 November 2026. **Substage 4.5 remains OPEN.** Continuation of [decomposition rigidity](erdos708-decomposition-rigidity.md), commit 78a8c538735d0090f4952f3c1b065e243378e130. We prove laminar duality for the signed block optimization, a reciprocal-weight bound on its total pair reserve without vertex multiplicity restrictions, and a genuine SIGNED obstruction for the restricted uniform/free-simplex block class on a canonical arithmetic family. We bypass that obstruction with an explicit global polynomial. A new arbitrary-rank conditional lifting theorem handles exact profiles of arbitrarily many inexpensive labels using a uniform exponential coefficient base and an explicit tail correction. It is not a universal proof of the remaining macroscopic-prime inequality. We use previous canonical transfer estimates as inputs, not an independently re-audited chain. No independent repository, stage 5, g(9), or g(10) work.

## 1. Conventions

Let P be a finite label set, costs x_i in (0,1], prices w_i in [0,1], K={D:x(D)<=1}. At core s in [0,1), write U_s(B)=(s+sum_B w_i-1)_+ and L_s(B)=(s+sum_B w_i-2)_+. At zero normalized core write U,L and normalized prices u_i. An exact certificate is a feasible-monomial polynomial with zero constant, G<=U on every target mask and G>=L on K. Its feasible values are nonnegative, its singleton coefficients vanish at zero core, and its coefficient base is 3, by the earlier report.

For a nonnegative finite canonical measure mu on K and certified blocks P_j, define v_j=mu G_j, where G_j is an exact local certificate. We retain the full v_j, including positive reserves on low-rank profiles. The fractional hyperforest constraints are
 sum_j alpha_j f_j(S)<=|S|-1 for all nonempty S,
 f_j(S)=(|S intersect P_j|-1)_+.                                      (F)
We can ignore blocks of size <=1 since their certificates vanish. For all other blocks (F) implies alpha_j<=1. We do not impose a separate vertex multiplicity restriction.

Arithmetic parameters are those of the previous report: fixed positive density rho>=rho0, bounded reciprocal active mass K0, Ucut=M^c, eta=sqrt(c), moderate exact smooth cores h<=M^(eta/2), unsaturated core s_h<1, externally squarefree retained canonical measure mu_h with full active external product <=M^(1-eta), cost x_p=log p/((1-eta)log M). V_U is the usual smooth-prime reciprocal sieve product. Limits at fixed c, then M to infinity, then c to zero are used below.

## 2. Signed optimal fractional hyperforest: laminar duality

The finite optimization is
 H(mu)=max {sum_j v_j alpha_j : alpha>=0, (F)}.
Its exact dual is
 H(mu)=min {sum_{|S|>=2} (|S|-1)y_S :
 y_S>=0, sum_{|S|>=2}f_j(S)y_S>=v_j for every j}.                      (1)
The same dual holds when v_j is the maximal mean over all exact certificates on a fixed block: the certificate box is compact, and choices on different blocks are independent before gluing. The family of all eligible blocks of a finite label set is finite.

**Theorem 1 (laminar signed dual).** There is an optimal dual whose positive support is laminar: any two supported sets are disjoint or nested. This holds for arbitrary finite block families and arbitrary real payoffs v_j.

Proof. Each f_j is supermodular, being a convex cardinality function of S intersect P_j. Equivalently its marginal for adding one label is nondecreasing. Primal feasibility and boundedness follow from alpha=0 and the pair constraints. Strong finite LP duality gives a minimizing dual. Restrict to sets of size at least two; the minimizing set is compact because the positive cost coefficients are >=1. Choose a minimizer maximizing sum |S|^2 y_S. If two supported sets A,B cross with nonempty intersection, move epsilon=min(y_A,y_B)>0 from each to A union B and A intersect B. Discard the intersection if it is a singleton, since its f_j and cost are zero. Supermodularity preserves all dual lower constraints and the objective is unchanged, using |A|+|B|=|A union B|+|A intersect B|. The secondary objective increases by epsilon*2|A minus B||B minus A|, less epsilon if a singleton is discarded. This is strictly positive in both cases. Contradiction. QED.

The laminar certificate is a useful dual structure, but it does not by itself give a lower bound for H(mu). The latter is the direction required for the problem. Related literature on hypergraphic LP uncrossing is David Pritchard, *The Hypergraphic Tutte/Nash-Williams Theorem via Integer Decomposition, Total Dual Laminarity, and Power Matroids* (2010), https://www.semanticscholar.org/paper/03d3c0dcae3fa903ca957bd63155e35ee09097f3, and M. Padberg and L. Wolsey, *Fractional covers for forests and matchings* (1984), https://doi.org/10.1007/BF02591725. These were located through Undermind; their full texts were unavailable there. The above proof is self-contained and does not rely on a purported identification of (F) with a standard hypergraphic matroid polytope. Richert's *Selberg's sieve with weights* (1969), https://doi.org/10.1112/S0025579300004563, was also surfaced as related background, not used as a proof input.

## 3. A reciprocal-weight dual bound: small blocks cannot pay even signed excess

Let m_i>0, K0=sum_i m_i, lambda(P_j)=sum_{i in P_j}m_i and e2(P_j)=sum_{i<k in P_j}m_i m_k. Suppose max_i m_i<=a, and every block has lambda(P_j)<=a.

**Theorem 2.** Every fractional hyperforest satisfies
 sum_j alpha_j e2(P_j)<=4aK0.                                       (2)
No bound on sum_{j:i in P_j}alpha_j is required.

Proof. Form a random subset S by independent inclusion with probability q_i=m_i/(2a). For a block, sum_{i in P_j}q_i<=1/2. For each distinct pair in the block the probability that precisely that pair is selected within the block is
 q_i q_k prod_{l in P_j minus {i,k}}(1-q_l)>=q_i q_k/2
by the union bound. Sum the mutually disjoint exact-pair events. Thus E f_j(S)>=e2(P_j)/(8a^2). Taking expectations in (F), using zero on the empty set and E(|S|-1)_+<=K0/(2a), yields (2). Equivalently y_S=8a^2 Pr(S), |S|>=2, is an explicit feasible dual for the pair objective. QED.

For any exact local certificate and feasible B, 0<=G_j(B intersect P_j)<=U(B intersect P_j)<=binom(|B intersect P_j|,2). Hence if m_mu(ik)<=B0 m_i m_k on feasible pairs and zero on other pairs, then
 H(mu)<=4B0 aK0                                                     (3)
for this block family. This bounds the entire signed local payoff, not merely coverage of overloaded faces. In canonical arithmetic m_i=1/p and B0=(1+e(c)+o_c(1)) M V_U/h by the previous sieve moment estimate. Formula (3) then sums over h without a multiplicity restriction or an unsigned overlap penalty.

## 4. An arithmetic SIGNED obstruction for uniform/free-simplex blocks

Take b=10^(-6) and
 P={p prime: M^(b exp(-1/2))<p<=M^b},  z_p=3/4 on P, zero elsewhere.
Write a0=b exp(-1/2)>0 for the lower logarithmic exponent, not the block mass cap. By prime Mertens K0=lambda(P)->1/2 and m_*=max_{p in P}1/p->0. Take c<a0 and eta small enough that x_p<=2b. All smooth cores have price zero. The active rank on a canonical row is at most 1/a0, but this construction can be made with b arbitrarily small, and the structural and pair bounds are independent of rank.

**Lemma 3.** Every block whose induced complex is a uniform cardinality complex or a join of a free simplex and a uniform complex has reciprocal mass <=3b for sufficiently large M (at fixed sufficiently small c).

Proof. Write F for the free vertices in a join representation (empty in the uniform case), P'=P_j minus F, and r for the residual uniform rank. Since F is a feasible face, its cardinality is <=1/a0, and its reciprocal mass is o(1). Set R0=floor(1/(2b))=500000. If |P'|<R0 the whole block has o(1) mass. Otherwise every R0-subset of P' is feasible already without F; the join property implies r>=R0. If r=|P'| the block has bounded cardinality (<=1/a0), hence o(1) mass. Otherwise let T=1-x(F)>0 be the residual budget. Every r-subset of P' has cost <=T and every (r+1)-subset cost >T. Thus at most r labels have cost <=T/(r+1), and at most r-1 have cost >T/r. All other labels lie in (T/(r+1),T/r]. Their reciprocal mass, after clipping to the active band, is <=log((r+1)/r)+o(1)<=1/R0+o(1)=2b+o(1) by Mertens, uniformly in the clipped endpoints (the active lower exponent is fixed positive). The bounded number of exceptional and free labels contributes o(1) uniformly. QED.

**Theorem 4.** For the above canonical data, every fractional hyperforest restricted to these structural block classes, even allowing arbitrary exact certificates and no vertex multiplicity bound, has a strictly positive signed residual:
 liminf [sum_h(mu_h L -sum_j alpha_{h,j} mu_h G_{h,j})]/M
 >=1/384-6b =15589/6000000>0.                                      (4)
The liminf is in the stated successive limits.

Proof. For the upper bound on the signed block mean combine Lemma 3, (3), K0->1/2, and V_U sum_{h smooth}1/h=1. It is <=6b M+e(c)M+o_c(M) for an e(c) tending to zero. This includes every possible positive reserve of each exact certificate, not just its required L value.

For the source lower bound let r(v) be the number of distinct active bases of v in J=[1,M]. All distinct active products of order 2,3,4 are <=M^(4b), so floor divisor counts give E_J binom(r,k)=K0^k/k!+o(1) for k=2,3,4. The error from repeated labels in reciprocal expansion is o(1), and the number of monomials is O(M^(4b)), hence floor errors are o(M). Pointwise 1_{r=3}>=binom(r,3)-4 binom(r,4), which gives a limiting lower bound (1/2)^3(1-1/2)/6=1/96 on the fraction of exact triples. Each squarefree exact triple has L=1/4. The external-square exceptions have o(M) rows by sum 1/p^2; the discarded smooth-core tail has e(c)M rows by the earlier smooth-core estimate. Exact triples have active product well below the retained cutoff for small c. Thus sum_h mu_h L>=M/384-e(c)M-o_c(M). Subtract the block upper bound. QED.

This is a signed obstruction, unlike the earlier mixed-triple unsigned-coverage example. It does NOT refute the requested theorem for hypothetical fixed-gap counterexamples, nor for arbitrary certified blocks. For instance I=J and A all integers divisible by an active prime, with M adjoined if needed, gives a positive-density positive witness with Phi_A(Z)<=n; the example is not a fixed-gap witness. The source slack is not asserted negligible for that A. More importantly the obstruction can be bypassed explicitly by a different certificate, as follows.

## 5. Bypass by a single artificially truncated uniform complex

The full induced complex in section 4 need not be uniform. But all subsets of size <=21 are feasible, so use the old uniform-rank-21 parity certificate on the whole active universe with the ARTIFICIALLY restricted monomial family |D|<=21. This is a valid target minorant everywhere, regardless of the actual complex. Its coefficient base is 3; on actual profiles of rank <=21 it satisfies G>=L, with G=1/2 and L=0 at exact pairs. On larger actual profiles it need not satisfy the source lower bound.

For all v, |G(v)|<=4^r(v). The nonnegative divisor expansion gives E_J 8^r<=prod_{p in P}(1+7/p)<=exp(7K0). Hence
 E_J [(L+|G|)1_{r>21}]<=2^(-20)exp(7K0).
Exact pairs have limiting density at least K0^2/2-K0^3/2 ->1/16, using 1_{r=2}>=binom(r,2)-3binom(r,3). Thus their reserve is at least 1/32 in the limit. The strict limiting difference is
 1/32-2^(-20)exp(7/2)>0.031.
Every used monomial has modulus <=M^(21b); the sum of count discrepancies from J to any length-M positive I is O(3^21 M^(21b))=o(M) uniformly. Actual capped prime-power load differs from first-price load on o(M) canonical rows, with bounded rank for this fixed b, and dominates it on every target row. Therefore for this example and all A,I
 Phi_A(Z)<=2n-S_A-[1/32-2^(-20)exp(7/2)]M+o(M).                     (5)
No separate block payment is added. This construction overcomes the specific signed obstruction even without cycles; it is not an exact certificate on the full induced complex. The broader lesson is that arbitrary approximate target minorants with controlled canonical tails can outperform exact local certificates restricted to structurally uniform induced blocks.

More generally if all costs are <=b and all subsets of cardinality R are feasible (Rb<=1), the same uniform-rank-R polynomial gives deficit on a canonical distribution bounded by 2^(1-R)exp(7K0) times its ambient mass, for every price vector and every R>=1. There is no claim that all active costs can universally be made small.

## 6. Global alternative: exact conditional inexpensive profiles with uniform coefficient control

This result does not assume hyperforest packing or any block multiplicity, and handles arbitrary expensive-label slices with possibly negative polynomial values on infeasible targets.

Split P into cheap labels C (x_i<=b) and remaining labels Q. Let R>=1 be an integer with Rb<1. Set Q'={q in Q:x_q<=1-Rb} and K'={E subset Q':x(E)<=1-Rb}. For each cheap subset A with |A|<R, set t_A=s+W(A). Suppose we have chosen any polynomial H_A on Q' supported on K' (allowing the constant), such that
 H_A(B')<=(t_A+W(B')-1)_+ on every B' subset Q',
 H_A(empty)=(t_A-1)_+,
 |[y_E]H_A|<=C1^|E| for E nonempty, with fixed C1>=1.
There is no required pointwise lower bound. For t_A>=1 the linear polynomial (t_A-1)+W(B') is available. For t_A<1 the zero polynomial is always available, or choose the optimal boxed certificate on the conditional canonical measure. In particular exact slice certificates can be used whenever known, after rescaling the budget.

Define the truncated interpolation and a positive majorant polynomial
 F(B)=sum_{D subset B intersect C, |D|<R}
       sum_{A subset D}(-1)^(|D|-|A|) H_A(B intersect Q'),
 T(B')=sum_{E subset B', E in K'} C1^|E|.
Finally define
 G(B)=F(B)- R 3^R binom(|B intersect C|,R) T(B intersect Q').          (6)

**Theorem 5 (bounded-norm conditional lifting).** G has zero constant, is supported on K, has coefficient base C2=max(6,C1), and satisfies G<=U_s on ALL target masks. If |B intersect C|<R then
 G(B)=H_{B intersect C}(B intersect Q').                            (7)
On masks of larger cheap rank, G<=0. No number-of-profiles factor appears in C2.

Proof. Every monomial has at most R cheap labels and an expensive subset of cost <=1-Rb, so it is feasible. Formula (7) is exact Boolean inversion with zero correction at rank <R. Its value is at most U_s by the slice upper bound and monotonicity on the omitted labels Q minus Q'. Its constant is H_empty(empty)=0.

For k=|B intersect C|>=R, |H_A(B intersect Q')|<=R T(B intersect Q'), since its constant <=|A|<R. Thus
 |F(B)|<=R T sum_{j<R}2^j binom(k,j)
         <=R 3^R binom(k,R)T.
The last inequality follows from binom(k,j)/binom(k,R)<=binom(R,j) for k>=R. Subtracting the correction in (6) makes G<=0. This controls even arbitrary negative slice polynomials on large targets: they cannot turn into an uncontrolled positive value through signed interpolation.

For the coefficient on cheap D of size j<R and expensive E nonempty, the interpolation has magnitude <=2^j C1^|E|, independently of the total number of cheap profiles. On pure cheap D its constant-slice coefficient is bounded by sum_{A subset D}|A|=j 2^(j-1)<=3^j for j>=1. In correction terms the cheap degree is exactly R, and the coefficient bound is R3^R C1^|E|<=6^R C1^|E|. The two cheap degrees do not overlap. These prove the asserted norm and support. QED.

## 7. Canonical averaged consequence with a single error budget

Apply Theorem 5 separately on each moderate unsaturated core h to the original first-price external weights, with cheap cost threshold b independent of c. Define good rows by |B intersect C|<R and x(B intersect Q)<=1-Rb. On good rows all expensive labels are in Q', (7) holds exactly and their desired source excess is (t_A+W(B intersect Q')-2)_+ with A the exact cheap mask. Let mu_{h,A}^{good} count those rows as a measure on the expensive masks. Then, for any of the chosen slices,
 sum_h mu_h(L_{s_h}-G_h)
 <= sum_{h,A} mu_{h,A}^{good}(L_{t_A}-H_{h,A}) + Err.                 (8)
The error Err is bounded using only K0,C2,R,b, not the number of profiles.

Here are the uniform bounds. On any canonical row, |G_h|<= (1+C2)^r and L_{s_h}<=r where r is its active external rank. The sum of both over rows with cheap rank >=R is at most
 2M 2^(-R) exp((2(1+C2)-1)K0),
using the nonnegative divisor exponential moment at base 2(1+C2). This estimate applies to the disjoint union of all cores. For bad expensive boundary x(B intersect Q)>1-Rb, split at total active rank T0. The contribution at rank>T0 has the same bound with T0 in place of R. At rank<=T0, assume Rb<1/2. One of the at most T0 expensive factors has cost >=1/(2T0); fix the product of the other expensive factors. The remaining largest prime's possible log exponent interval has width at most Rb(1-eta) and lower endpoint (after clipping) >=(1-eta)/(2T0). By Mertens its reciprocal mass is O_{T0}(Rb)+o_c(1), uniformly in the fixed other factors. Sum their reciprocal products using bounded K0 and floor counts on J. This bounds the number of such canonical rows by O_{K0,T0}(Rb M)+o_c(M); multiplying by the fixed rank norm bound controls their contribution to Err.

Consequently for every delta>0 and fixed K0,C1 one may choose R,T0 large and then b>0 small, independently of c,M, so Err<=delta M+o_c(M) for sufficiently small c and large M. The polynomial coefficient base remains C2, including as delta decreases with corresponding choices of R and b.

By the earlier signed transfer on retained cores (coefficient reciprocal norm <=exp(C2 K0), plus external-square and boundary tails, smooth-core truncation, and disjoint saturated-core payment), this proves
 Phi_A(Z)<=2n-S_A+
  sum_{h,A} mu_{h,A}^{good}(L_{t_A}-H_{h,A})
  +delta M+e_{K0,C2}(c)M+o_c(M).                                    (9)
Here A in the double sum denotes the exact cheap subset, not the original source set in Phi_A. S_A is the original full source-selection slack, subtracted exactly once. The bracket is SIGNED and all negative reserves of the optimized slices survive. The error bound uses all canonical rows, not just the original selected source rows. There is no separate independent payment for the cheap labels.

This result reduces the construction to macroscopic labels with costs >=b without forcing the low-cost price pattern into a uniform block or assuming exact inexpensive divisibility profiles can be imposed on the targets with zero cost. The interpolation tax is on the canonical tail; it is not a claim that the actual interval has bounded active rank. The parameter b is chosen sufficiently small after fixing the desired error, so the remaining macroscopic complex has finite but not uniformly fixed rank as the error tends to zero. This is an analytical lifting theorem, not an assertion that the remaining conditional optima are bounded by their desired source excess.

### An unconditional slice bound

When t_A<1 let d=1-t_A and choose H_A(B')=sum_{q in B'}(w_q-d)_+. This is a target minorant by the exact prior core normalization. The source deficit is <=d(sum_{q in B'}min(w_q/d,1)-2)_+ <=binom(|B'|,3). When t_A>=1 the linear upper hinge described above has nonpositive source deficit. Thus even without a single nontrivial expensive certificate, the total signed residual in (9) is bounded by
 M sum_{distinct feasible triples q1,q2,q3 in Q'}1/(q1 q2 q3)
 <= M lambda(Q')^3/6.                                               (10)
Use floor divisor counts on J, counting each row only once across h and exact cheap subsets. In particular an arbitrarily complicated low-cost system can be processed at arbitrary rank, with only a cubic expensive-label residual and a controllably small tail. If that expensive triple sum vanishes the argument gives coefficient two at positive density. One may also insert earlier certified expensive slice polynomials instead of the singleton one. These are sufficient classes and a quantitative bound, not a proof that the triple residual vanishes universally.

## 8. Verification and limitations

Exact Wolfram evaluations checked supermodularity in a crossing-pair instance, the strict rational margin in (4), a small full-simplex conditional interpolation, and the genuinely signed interpolation for a rank-two expensive complex and three cheap labels with saturated and unsaturated slices. In the latter test there were 128 target masks, 77 good masks, zero upper or good-source violations, zero nonfeasible monomials, zero coefficient norm violations, and zero constant. Symbolic undefined-global-name warnings were returned and are preserved in the raw output; the exact numerical outputs were returned. These finite checks are not a proof of the arithmetic sieve transfer or the universal inequality. The analytic proofs above do not use grid verification.

The limited literature search through Undermind did not locate a ready-made result implying the canonical signed compensation; only metadata/abstracts of related LP and sieve papers were used. No priority claim or independent full proof-chain audit is made.

| Claim | Status |
|---|---|
| Laminar dual for signed fractional hyperforest optimization | PROVED |
| Reciprocal pair-reserve bound without vertex multiplicity restriction | PROVED |
| Canonical signed obstruction for uniform/free-simplex block hyperforests | PROVED (not a fixed-gap counterexample) |
| Explicit global certificate bypassing the obstruction | PROVED |
| Arbitrary-rank conditional lifting, exponential base max(6,C1) | PROVED |
| Canonical signed bound with explicit tail and cubic macroscopic residual | PROVED using previous transfer |
| Universal control of optimized macroscopic conditional residuals by S_A | OPEN |
| Substage 4.5, stage 4 | OPEN |

The remaining requirement is a genuine universal estimate on the signed conditional optima in (9), or a new construction with equivalent quantitative control. The obstruction in section 4 rules out treating the restricted structural block family as automatically adequate, even after including reserves. No new unsigned decomposition claim, no changes to previous reports, no independent repository inspection, no stage-5 or finite g(9),g(10) work.
