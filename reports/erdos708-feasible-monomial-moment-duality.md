# Feasible-monomial conjecture: automatic coefficient bound, moment duality, and two-sided ordered sieve certificates

30 November 2026. Continuation of [dense signed four-factor transfer](erdos708-dense-signed-four-factor.md), §7.

**Status:** the general existence conjecture remains open in this report. The exponential coefficient condition is automatic, not an additional conjecture. We prove the finite certificate for arbitrary binary prices and for a genuinely mixed class, with no rank restriction. A stronger threshold-by-threshold approach is refuted by an exact rational moment obstruction. We also give an exact robust dual formulation of a weaker, averaged certificate sufficient for the arithmetic problem. None of these results establishes unrestricted coefficient two. Stages 4 and 5 remain open.

## 1. The question and the automatic norm bound

Let P be a finite label set, with costs x_i in (0,1], weights w_i in [0,1], and core 0<=s<1. Write x(B)=sum_{i in B}x_i, W(B)=sum_{i in B}w_i, and K={D subset P:x(D)<=1}. Define U(B)=(s+W(B)-1)_+, and L(B)=(s+W(B)-2)_+.

The conjecture is the existence of a polynomial
\[
 G(B)=\sum_{\substack{\varnothing\ne D\subseteq B\\D\in K}}a_D
\]
with G<=U on every B, and G>=L on K.

**Proposition 1.** If such a polynomial exists, then it automatically satisfies the required uniform exponential coefficient estimate, with C=3.

Indeed on every D in K, all its subsets are also in K and 0<=G(E)<=U(E)<=|E|. Boolean Möbius inversion gives
\[
 a_D=\sum_{E\subseteq D}(-1)^{|D|-|E|}G(E),
 \qquad |a_D|\le\sum_{E\subseteq D}|E|
             =|D|\,2^{|D|-1}\le3^{|D|}.
\]
The last inequality follows immediately at |D|=1,2, and then by induction since 2(k+1)/k<=3 for k>=2. The empty coefficient is zero. This argument applies to every feasible certificate, not just to a chosen optimal solution. Thus there is no separate quantitative obstruction from coefficient growth: unrestricted finite feasibility implies the precise uniform conjecture in §7 of the preceding report.

The reduction to core zero is also exact. Set d=1-s>0, v_i=min(w_i/d,1) and b_i=(w_i-d)_+, so w_i=b_i+d v_i. If any b_i>0 then sum_{i in B} v_i>=1; otherwise all b_i in B vanish. Hence
\[
 U(B)=\sum_{i\in B}b_i+d(\sum_{i\in B}v_i-1)_+ .
\]
If H is a certificate at core zero for v, then G(B)=sum_{i in B}b_i+d H(B) is a certificate at core s. For its lower bound use
\[
 (\sum_{i\in B} w_i-1-d)_+
 \le \sum_{i\in B} b_i +d(\sum_{i\in B} v_i-2)_+,
\]
since 1+d>=2d. The singletons are feasible. Therefore it suffices to solve core zero for all weights.

For each fixed finite label set rational costs and weights suffice: scale the costs slightly down so every feasible cost is strictly less than one while every infeasible cost is still greater than one (finitely many inequalities), and approximate rationally without changing the complex. Approximate prices by rational values in [0,1]. Proposition 1 makes the feasible coefficient boxes compact, and the hinge inequalities are continuous in prices. A limit of certificates gives a certificate for the original real input. This does not bound the number of labels or denominators and is not a finite exhaustive algorithm.

## 2. Exact dual characterization: matching feasible moments

For a finite nonnegative measure lambda on the Boolean cube define m_lambda(D)=sum_{B containing D}lambda(B). Consider probability laws mu,nu, where mu is supported on K and nu is arbitrary. The following is **equivalent** to unrestricted certificate existence for the fixed cost and price input:
\[
 \boxed{
 m_\mu(D)=m_\nu(D)\quad(\varnothing\ne D\in K)
 \ \Longrightarrow\ 
 \mathbb E_\mu L\le\mathbb E_\nu U .
 } \tag{M}
\]
Equivalently, since singleton moments match and E_mu W=E_nu W,
\[
 \mathbb E_\nu\min(W,1-s)
       \le \mathbb E_\mu\min(W,2-s).                    \tag{C}
\]

Proof. A polynomial certificate transfers its expectation exactly under the moment constraints, giving (M). Conversely write the upper and lower inequalities as a finite system of linear inequalities in the free coefficients a_D. Farkas' lemma says infeasibility produces nonnegative multipliers nu(B) on upper inequalities and mu(B) on lower inequalities, with
\[
 \sum_B\nu(B)1_{D\subseteq B}
   =\sum_{B\in K}\mu(B)1_{D\subseteq B}
       \quad(\varnothing\ne D\in K),\qquad
 \sum_B\nu(B)U(B)<\sum_{B\in K}\mu(B)L(B).
\]
The masses need not initially agree. Add mass at the empty set to the smaller measure; the moments under consideration and both objectives are unchanged. Normalize by the common positive mass. This gives a counterexample to (M). Conversely any such counterexample refutes feasibility. Proposition 1 then supplies the uniform norm for free whenever (M) holds. This is an equivalence, not merely a necessary condition. No moment for an infeasible monomial is assumed.

A proof of (C) for general measures on the threshold complex would solve the finite problem. A counterexample with rational costs, weights and measures could be verified by checking finitely many integer moment equations and a strict rational inequality. The original moment inequality has not been proved or refuted in this run.

## 3. Ordered sieve polynomials for the Boolean union

Here is an exact construction which controls all target subsets simultaneously. It does not use a probabilistic model of target divisibility. Fix a positive budget R, a set of labels with costs x_i>0, and a total order of nondecreasing cost (ties fixed). Let y_i(B)=1_{i in B}. For nonempty D put r(D)=its smallest label and
\[
 T_D(B)=(-1)^{|D|-1}y_D(B)\prod_{i<r(D)}(1-y_i(B)),\qquad
 y_D=\prod_{i\in D}y_i.
\]
The Boolean union 1_{B nonempty} is exactly sum of the singleton T_D. For any D use the identity
\[
 T_D=(-1)^{|D|-1}y_D+\sum_{i<r(D)}T_{D\cup\{i\}} .
\]
It follows by telescoping the product over the predecessors of r(D). In the expansion tree, each nonempty D appears at most once, by successively adjoining smaller labels to its largest label.

**Upper union polynomial A_R.** Assume all individual costs <=R. Start from the singleton nodes. At a negative node (even |D|), if x(D)+x_{r(D)}>R, discard the whole T_D, replacing it by zero. Otherwise expand it. Always expand positive nodes. Every included monomial is feasible at budget R: a positive child of an expanded negative node costs at most x(D)+x_{r(D)}<=R, and the root singletons are feasible. Included negative nodes themselves satisfy the stopping condition in the opposite direction. The coefficients are in {-1,0,1}; discarded negative functions are nonpositive on all Boolean profiles. Hence
\[
 A_R(B)\ge1_{B\ne\varnothing}\quad\hbox{for all }B.
\]

**Lower union polynomial B_R.** Reverse the stopping parity: discard a positive (odd) node if x(D)+x_{r(D)}>R; always expand negative nodes. A positive singleton can be discarded if its size is too large, so no assumption that all individual costs <=R is needed. If R<=0 take the zero polynomial, which suffices for an empty feasible projection. Every expanded negative node has an expanded positive parent satisfying the spare-cost condition, hence is feasible. Discarded positive functions are nonnegative. Thus B_R(B)<=1_{B nonempty} for every B, again with coefficients in {-1,0,1} and support on feasible nonempty monomials.

**Exact error on feasible profiles.** Suppose x(B)<=R and B nonempty. A discarded T_D contributes a nonzero value at B only if D subset B and r(D) is the smallest label of B. Every omitted label in B then has cost >=x_{r(D)}. If D is a proper subset, x(D)+x_{r(D)}<=x(B)<=R, contradicting its discard condition. Therefore a nonzero discarded term must have D=B. The tree contains at most one such node. This proves
\[
 \begin{array}{c|c|c}
 & |B|\text{ odd}&|B|\text{ even and nonzero}\\ \hline
 A_R(B)&1&1\text{ or }2\\
 B_R(B)&0\text{ or }1&1 .
 \end{array}                                               \tag{S}
\]
Both are zero at the empty set. A_R is defined in the upper construction under its individual-cost assumption; B_R is always defined. This parity table holds at arbitrary feasible rank. On infeasible profiles these polynomials need not be bounded below or above respectively; the indicated one-sided bounds are the only ones used. The argument is a finite ordered inclusion-exclusion construction, related to upper/lower combinatorial sieve weights.

## 4. Finite certificate for binary prices and a mixed class

Delete zero-price labels. If all remaining prices are one and s=0, set
\[
 G(B)=|B|-A_1(B).
\]
This is supported on feasible monomials. On all B, G<= (|B|-1)_+. On feasible B, (S) gives G>= (|B|-2)_+ (check also B empty and singleton). Thus the entire finite binary-price conjecture holds, with coefficients of magnitude at most one, independently of rank and all population sizes. Arbitrary core s follows by Proposition 1's core normalization, or directly because normalized binary prices remain binary. This is a combinatorial strengthening of the independent binary-price arithmetic result, not a claim that the binary arithmetic regime itself is new.

We next allow arbitrarily many fractional prices. Let P_1={i:w_i=1}, P_f={i:0<w_i<1}; again ignore zeros. For B write N=|B intersect P_1| and V=sum_{i in B intersect P_f}w_i. Work first at s=0.

**Theorem (fractional mass at most one on feasible faces).** The full finite certificate exists if
\[
 \boxed{\sum_{i\in D\cap P_f}w_i\le1
          \qquad\text{for every }D\in K .}               \tag{FM}
\]
There is no restriction on the number of fractional labels in the universe or on feasible rank.

For each fractional label q use the lower union polynomial on unit-price labels at budget R_q=1-x_q, constructed in §3. Define
\[
 G(B)=N-A_1(B\cap P_1)+
       \sum_{q\in B\cap P_f} w_q B_{1-x_q}(B\cap P_1).
                                                               \tag{P}
\]
The upper union A_1 is on the unit labels only. Every monomial from the last sum includes q and a feasible-at-budget-1-x_q unit-label monomial, hence is feasible at budget one. Different fractional roots produce different monomials, each with magnitude <=w_q. The first two terms use only unit labels.

On every target profile, N-A_1<= (N-1)_+ and each lower union is <=1_{N>0}. If N=0 both terms of (P) vanish. If N>=1,
\[
 G(B)\le N-1+V=(N+V-1)_+.
\]
This is one global bound on the actual hinge, so no separate payment for fractions and units can double spend it.

On a feasible profile containing q, its unit subset is feasible at budget 1-x_q. If N>=2 is even, (S) implies every lower union in (P) equals one and the binary part is at least N-2. Thus G>=N+V-2, and G>=0. If N is odd, A_1=1 and all lower unions are nonnegative; G>=N-1>=0. Under (FM), N-1>=N+V-2. If N=0, G=0 and V<=1 implies no required excess. This completes the proof.

Without (FM) the very same polynomial remains a valid target minorant and is nonnegative on all feasible profiles. Its source deficit obeys the explicit pointwise estimates
\[
 (N+V-2)_+-G(B)\le
 \begin{cases}
 (V-2)_+,&N=0,\\
 (V-1)_+,&N\text{ odd},\\
 0,&N\ge2\text{ even}.
 \end{cases}                                              \tag{D}
\]
These are signed inequalities; a deficit may be negative. In particular (D) gives a partial global compensation for unrestricted mixtures when there are unit prices, even without (FM). This polynomial does not require a rank bound.

For nonzero core s apply the normalization v_i=min(w_i/(1-s),1), b_i=(w_i-(1-s))_+ from §1. The sufficient condition is (FM) for the normalized v_i, and the resulting G is sum b_i+(1-s) times (P). For example, if at most one fractional original label can occur in any feasible set, the condition holds for every core after normalization. The condition also allows multiple fractional labels whose total normalized fractional load is <=1 on every feasible set.

This theorem cannot simply be applied repeatedly to partition the fractional set into several classes of mass <=1. The single-unit slack N-1 in the odd case is shared by all fractional classes, and the target hinge itself is shared. No proof for several unrestricted interacting fractional classes follows.

## 5. A strict obstruction to the stronger marginal-threshold approach

One attractive induction would build the full hinge from ordered marginal increments. A sufficient event comparison for this approach would be
\[
 \mu\{W>u+1\}\le \nu\{W>u\}
       \quad (0\le u\le1)                               \tag{T}
\]
for all matching feasible-moment laws of §2. This is stronger than (M), and **is false**, even with seven labels.

Number the labels 1 through 7, use costs (4,4,9,9,3,4,12)/19 and weights (10,6,8,10,7,7,10)/10. Encode a subset by its bitmask b=sum_{i in B}2^(i-1). The following two laws use integer masses divided by 30; omitted masks have mass zero.

| Source mask | Mass | Target mask | Mass |
|---:|---:|---:|---:|
|7|1|0|3|
|11|1|3|2|
|12|3|17|2|
|21|1|18|2|
|22|1|33|2|
|25|1|34|2|
|26|1|48|2|
|37|1|55|1|
|38|1|59|1|
|41|1|70|2|
|42|1|74|2|
|51|2|77|2|
|52|1|84|2|
|56|1|88|2|
|65|2|100|1|
|66|4|104|1|
|80|4|108|1|
|96|3|||

Both total masses are 30. Every source mask is feasible, and there are 47 feasible masks including the empty mask. For each of the 47 masks d, summing masses of masks b with bitwise AND(b,d)=d gives exactly the same value for the two laws. These are finite integer equalities verified by the included Wolfram code (not floating point assertions).

At u=4/10, all 30 source mass units have W>14/10, whereas only 27 target mass units have W>4/10. Thus (T) fails by 1/10. The original hinge comparison is NOT violated by this pair: source sum of (10W-20)_+ in the integer mass units is 68; target sum of (10W-10)_+ is 355. The normalized difference is -287/300. Indeed the threshold difference (unnormalized mass) for u=0,0.1,...,1 is
\[
 (3,3,3,3,3,3,-1,-8,-11,-11,-13).
\]
Pointwise marginal-threshold inequalities cannot be demanded in the abstract moment problem without extra hypotheses. An integrated inequality or a joint allocation of slack may still work. This example does not refute the original feasible-monomial conjecture or the Erdős–Surányi assertion.

An additional limitation of a naive ordered Newton approach is worth recording. For a cap f(W)=min(W,1), write exact finite differences in decreasing cost order. Stopping the expansion at a node D when x(D)+min_{i in D}x_i>1 leaves at most one suffix node on a feasible B (by the same cost argument as §3, for the expansion without absence factors). One can upper-bound a residual finite difference Delta_D f(u) by its supremum over u>=0. But its oscillation need not be <=1, unlike a signed Boolean union node. For instance four unit-cost *price steps* of size 1/2 give Delta^4 f(0)=1, Delta^4 f(1/2)=-1/2, hence oscillation at least 3/2. These are prices, not label costs; take any four sufficiently small positive costs for the finite-difference illustration. This blocks a direct extension that simply replaces every residual by its supremum and charges at most one unit of error. It is not an impossibility result for optimized polynomials.

## 6. A weaker sufficient arithmetic formulation with an exact robust dual

Although unrestricted finite feasibility remains the cleanest route, a pointwise lower bound on every abstract feasible face is stronger than the arithmetic argument requires. We give a precise relaxation, including its coefficient control, rather than drop that control without justification.

Fix a finite positive measure mu supported on feasible faces of a given input and let A_D=C^{|D|} for nonempty feasible D, with a fixed C>=1. Consider
\[
 \mathcal V(\mu)=\max\Big\{
     \sum_B\mu(B)G(B):
     G(B)\le U(B)\ \forall B,\quad
     |a_D|\le A_D,\quad a_\emptyset=0
                      \Big\}.
\]
This finite optimization is feasible (G=0) and bounded by the box constraints. LP duality gives the exact formula
\[
 \boxed{\mathcal V(\mu)=
  \inf_{\nu\ge0}
     \left[\sum_B\nu(B)U(B)
         +\sum_{\varnothing\ne D\in K}
                    A_D|m_\mu(D)-m_\nu(D)|\right].}      \tag{R}
\]
Here nu runs over all finite nonnegative measures on all subsets; no mass normalization is required. To verify (R), use multipliers nu(B)>=0 for the pointwise upper inequalities and positive/negative multipliers for the coefficient box. Eliminating the latter gives the weighted absolute discrepancy, the support function of the box. Finite LP strong duality applies. Thus an averaged certificate with mean source shortfall at most E exists if and only if for all nu the right-hand expression in brackets is >=sum_B mu(B)L(B)-E.

In particular, it is sufficient to prove this robust inequality only for the canonical measures that arise in the arithmetic transfer, rather than for every abstract source measure. Here are the details of the implication.

Use the setup of §§4,7 of [the preceding report](erdos708-dense-signed-four-factor.md): bounded active reciprocal mass K0, U_cut=M^c, eta=sqrt(c), moderate exact small cores h<=M^(eta/2), unsaturated price s_h<1, external labels in (U_cut,M^(1-eta)], costs log(p)/((1-eta)log M). At fixed h let mu_h be the unnormalized measure of *all* canonical rows with that exact core, external squarefreeness, and full priced external product <=M^(1-eta), using their active-label subsets as masks. Its support is feasible. Multiplicity is retained, including all unpriced cofactors. Suppose for every such input and h the inequality after (R) is proved with E<=epsilon times the mass of mu_h, a coefficient base C fixed independently of M,c (it may depend on the desired epsilon and K0). Then choose the resulting polynomial separately at each h. It is a pointwise target minorant but need only pay the *mean full canonical excess* of mu_h. The full excess includes all A rows in that profile, so it suffices for an arbitrary A without a pointwise lower bound on every row.

Transfer the signed polynomial with the same two-sided fundamental-lemma estimates as in the preceding §7. Its reciprocal coefficient norm is at most exp(C K0), since
\[
 \sum_D |a_D|\prod_{p\in D}p^{-1}
 \le\prod_{p\in Q}(1+C/p).
\]
Summing over cores costs V_U times the reciprocal smooth-core sum <=1. The total mean error from (R) is <=epsilon M. On rows excluded from mu_h but still included in the transferred polynomial, negative values must be accounted for: |G(B)|<=(1+C)^r. The previous exponential moment of active rank gives a uniform integrable tail on the canonical interval. For any fixed rank bound R0, the number of boundary rows whose priced product exceeds M^(1-eta) is O_{K0,R0}(eta M)+o_c(M), by fixing all but the largest prime and Mertens; the external-square exception costs o_c(M). First choose R0 large for this fixed C to bound the tail, then c small for boundary/sieve/core errors, then M large. Saturated profiles use the separate linear payment in the preceding report, disjoint from the unsaturated hinge. We conclude Phi_A(Z)<=2n+epsilon M+o_epsilon(M) with arbitrarily small extra errors, which excludes a fixed-gap witness at positive density after choosing epsilon small. The previous fixed-floor reduction supplies the bounded reciprocal mass for such a witness.

This is a weaker sufficient formulation because only the actual canonical measures require the robust inequality, not all arbitrary measures supported on a threshold complex. It does not remove the need to prove that inequality. In particular an unbounded-coefficient averaged LP alone would not justify arithmetic transfer; (R) retains the norm constraint explicitly. No new proof of (R)'s required lower bound for all canonical measures is claimed.

## 7. Arithmetic implications and density status

For binary normalized prices or the mixed class (FM), the explicit finite certificates prove the positive-density coefficient-two dual estimate in the framework of the preceding signed transfer. For the mixed class the needed (FM) is on the normalized external price vector at every retained unsaturated profile and on all feasible external sets. For example it holds if fractional-priced external primes can never occur together in a feasible divisor (at most one per profile). Proposition 1 supplies the same uniform C=3 needed in that transfer; the actual construction has even smaller coefficients. This is not a reduction of arbitrary positive-density prices to that class.

For arbitrary fixed-gap witnesses the remaining obligation is (M), or the weaker canonical robust inequality from §6, for genuinely unrestricted interacting fractional prices. The seven-label threshold counterexample shows why a proof must account for integrated slack, rather than assert every separate marginal comparison. The new finite formulations keep all monomials within the cost threshold and preserve all source multiplicities.

If (M) is established for arbitrary weights, Proposition 1 and the preceding §7 provide the full dense proof (with the order of limits rank cutoff, then c, then M, and with error measured relative to fixed positive density). The price-floor reduction and cap domination are dependencies of that implication, not re-audited here. At positive density the ordinary product relaxation can be rounded at cost pi(M)=o(n), using one constraint per prime and full interval capacity for any slack repair. Combine with the previously stated vanishing-density and independent sparse results by taking a convergent density subsequence of a fixed-gap sequence. This would complete stages 4 and 5, conditional on those prior results. There is no claim of completion here, and the independent proofs were not fully audited or replayed in this run. The independent repository was not modified.

## 8. Verification, limitations, and status

The accompanying Wolfram code verifies the exact parity sieve and mixed certificate on finite rational test grids, as well as every moment equality in the strict seven-label counterexample to (T). Recorded output:
* Upper/lower sieve and mixed grid: {2016, 0, 24800, 0} (counts and failures).
* Moment obstruction: {30, 30, 47, True, True, 30, 27, -287}.
* Expanded obstruction check: {30, 30, 47, True, True, {3,3,3,3,3,3,-1,-8,-11,-11,-13}, {1,-1,0,0,-1,0,-10}, 68, 355}. The penultimate list is the maximum threshold difference after removing each single label from the same example's price evaluation, not a proof of minimality.

All new affirmative finite results above have analytic proofs independent of these grid checks. The searches for further general constructions via finite moment LPs and symmetric count profiles did not yield a verified counterexample to (M), but no conclusion of universal feasibility is drawn from them. Only the exact Wolfram checks are recorded as replayable certificates in this report. No g(9),g(10) computations, no Lean verification, no independent full-chain audit, and no literature-priority claim.

| Result | Status |
|---|---|
| Absolute exponential coefficient bound given existence | PROVED, C=3 |
| Reduction to zero core and rational data | PROVED |
| Equivalence to matching feasible-moment laws | PROVED |
| Unrestricted-rank binary certificate | PROVED |
| Mixed certificate under (FM), and residual (D) | PROVED |
| Separate marginal-threshold comparison (T) | REFUTED by exact rational example |
| Robust averaged LP (R) and conditional arithmetic transfer | PROVED as a reduction |
| Arbitrary mixed-price existence, or the required canonical robust bound | OPEN |
| Stage four, stage five, universal coefficient two | OPEN |
