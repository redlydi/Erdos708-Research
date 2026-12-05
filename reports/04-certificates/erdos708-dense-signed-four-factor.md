# Signed marginal-hinge polynomials: four significant factors and a dense certificate problem

30 November 2026. **Stage four remains open.** This report proves a global signed-polynomial transfer at positive density, improving the previous three-factor inverse obstruction to a five-factor obstruction. It also gives a sufficient finite combinatorial certificate problem whose solution with a uniform coefficient bound would settle the remaining positive-density range. Finite experiments do not settle that problem.

## 1. Setup and dependencies

Let J=[1,M] intersect Z, I any interval of M consecutive positive integers, A subset J of size n, rho=n/M>=rho0>0. Let F(x)=(x-1)_+, X(v)=sum_{p<=M} z_p v_p(v), 0<=z_p<=1, and Phi_A(V)=sum_A V-sum_I F(V). We work with the capped load
\[
 Z(v)=\sum_{p\le M}\min(z_pv_p(v),1),
 \qquad \Phi_A(X)\le\Phi_A(Z).
\]
See [slow-density-and-fixed-gap](../03-transfer/erdos708-slow-density-and-fixed-gap.md), §§2,9–11, for the exact cap, the bounded exponential moment and the fixed-gap price-floor reduction. We read that report and Denis's [density proof](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/density_2026_11_26/PROOF.md), [bounded-rank proof](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/density_and_gluing_2026_11_26/BOUNDED_RANK.md), [price and inverse results](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/twelve_routes_2026_11_26/PRICE_AND_INVERSE.md), [two spares](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/uniform_three_2026_11_26/TWO_SPARES.md), and [binary prices](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/cofactor_flow_2026_11_26/MIXED_BINARY_PRICES.md).

In particular, by the preceding §9, a hypothetical fixed positive-density gap for the original prices gives a capped witness with a fixed gap and prices in {0} union [beta,1] for fixed beta>0. Its active support Q={p<=M:z_p>0} has
\[
 \mu_Q=\sum_{p\in Q}1/p\le K
\]
with K an absolute constant depending on beta. This follows from the preceding uniform bound on the weighted capped mean for positive witnesses. We take this reduction as an input, not an independently re-audited theorem. Our new arithmetic bound applies to any capped vector with this reciprocal mass bound, whether or not optimal. The coefficient estimates below may depend on K and rho0. We do not assume dispersion of optimal prices, bounded full rough rank, or relative comparison of arbitrary short stopping banks.

For clarity, the exponential moment of active rank r_Q(v)=# {p in Q:p|v} on J follows directly:
\[
 E_J e^{t r_Q}\le\prod_{p\in Q}(1+(e^t-1)/p)\le
 \exp((e^t-1)K)\qquad(t>0).
 \tag{1}
\]
This uses only canonical floor counts and nonnegative divisor increments. Since Z<=r_Q, it also gives uniform integrability of the full source load. No corresponding target exponential-moment bound is needed.

We establish
\[
 \boxed{\Phi_A(Z)\le2n+14M\mathcal M_5(c)
             +e_K(c)M+o_c(M),\qquad e_K(c)\to0,}
 \tag{2}
\]
where
\[
 \mathcal M_5(c)=
 \sum_{\substack{M^c<p_1<\cdots<p_5,\ p_i\in Q\\p_1\cdots p_5\le M}}
              \frac1{p_1\cdots p_5}.
\]
All errors are uniform over A,I and permitted price vectors for fixed c,K,rho0; M tends to infinity before c tends to zero. This is an upper bound with an explicit remaining term, not a proof that the term vanishes.

## 2. A pointwise signed polynomial for arbitrary target profiles

First consider an abstract finite ordered set of labels with positive costs x_i and prices 0<=w_i<=1. A subset is called feasible when its cost sum is at most one. The order is increasing cost, breaking ties once. For a core price 0<=s<1 set d=1-s. For each label q let
\[
 C_q=\{p<q: x_q+2x_p\le1\},\quad
 b_q=(w_q-d)_+,\quad A_q=\min(d,w_q),\quad
 a_{qp}=\min\{A_q,(w_p-(d-w_q)_+)_+\}.
\]
For any subset B of labels (not necessarily feasible), define
\[
 G_s(B)=
 \sum_{q\in B}\left[
 b_q+\sum_{p\in C_q\cap B}a_{qp}
 -\frac1{A_q}\sum_{\substack{p<r\\p,r\in C_q\cap B}}a_{qp}a_{qr}
 \right].                                               \tag{3}
\]
The fraction is zero when A_q=0, in which case every a_{qp}=0. All monomial coefficients have absolute value at most one because 0<=a_{qp}<=A_q<=1. Each pair/triple is counted at most once (its largest label q is the root). Every nonzero monomial uses a feasible subset: the triple condition follows from x_p,x_r <=(1-x_q)/2. Thus even if B has huge cost or rank, the polynomial depends only on feasible one-, two-, and three-label divisibility moments.

**Lemma 1 (target inequality).** For every B, without any bound on |B|,
\[
 \boxed{G_s(B)\le F(s+\sum_{q\in B}w_q).}                 \tag{4}
\]
Proof. The actual marginal increase of F at q, when the prior weight is u>=0, equals
\[
 F(s+u+w_q)-F(s+u)=b_q+\min\{A_q,(u-(d-w_q)_+)_+\}.
\]
Let u be the sum of ALL preceding prices in B, not just C_q. For A_q>0 set t_p=a_{qp}/A_q. These numbers are in [0,1]. The two-term Bonferroni lower bound for the union of independent events with probabilities t_p gives
\[
 \sum t_p-\sum_{p<r}t_pt_r\le1,\qquad
 \sum t_p-\sum_{p<r}t_pt_r\le\sum t_p .
\]
If at least one a_{qp}>0, then sum a_{qp} <= (sum_{p in C_q intersect B} w_p-(d-w_q)_+)_+: each positive term subtracts the same nonnegative offset and is possibly capped. If all are zero this inequality is trivial. Consequently the bracket in (3) is bounded above by the actual marginal increment at q. The same is immediate if A_q=0. Sum the marginals in order, with F(s)=0. This proves (4). It allows arbitrarily many target labels and arbitrary overlapping triples. In particular no second use of a target hinge is hidden in this bound. □

The earlier variant subtracting min(a_{qp},a_{qr}) in each triple is also a pointwise minorant, but the product divided by A_q is smaller, and will be crucial for four source labels. This uses Bonferroni in a finite auxiliary probability space; there is no probabilistic assumption on I.

## 3. Exact four-label compensation

**Lemma 2 (source inequality).** For every feasible B with |B|<=4,
\[
 \boxed{0\le G_s(B),\qquad
              (s+\sum_{q\in B}w_q-2)_+\le G_s(B).}       \tag{5}
\]
This holds for arbitrary prices and arbitrary core s in [0,1).

Proof. We first reduce to s=0. Put v_i=min(w_i/d,1); then w_i=b_i+d v_i, A_i=d v_i, a_{ip}=d(v_i+v_p-1)_+. Consequently
\[
 G_s(B;w)=\sum_{i\in B}b_i+dG_0(B;v).
\]
If G_0>= (sum v_i-2)_+, it follows that G_s>=0 and G_s>= (sum w_i-(1+d))_+, because 1+d>=2d and sum b_i>=0. This proves the reduction.

Consider s=0 and prices v_1,...,v_k in cost order. In (3) every root has at most three present predecessors, so its bracket is nonnegative: the expression sum t_i-sum_{i<j}t_it_j is multiaffine on [0,1]^l, l<=3, and at the Boolean vertices it equals j-binomial(j,2)>=0. Thus G_0>=0.

For k<=2 this suffices. For k=3, label 2 includes label 1 as an eligible predecessor since x_2+2x_1<=x_1+x_2+x_3<=1. Their combined unpaid weight (price minus bracket) is min(v_1+v_2,1). Label 3 has unpaid weight at most 1 by nonnegativity of its bracket. Hence total unpaid weight <=2.

For k=4, label 2 includes 1, label 3 includes both 1 and 2, and label 4 includes both 1 and 2 and possibly 3. For example x_3+2x_2<=sum_i x_i because x_2<=x_1+x_4, and x_4+2x_2<=sum_i x_i because x_2<=x_1+x_3. These inequalities require only cost order and feasibility.

Write a=v_1,b=v_2, u=1-a,v=1-b, m=min(u,v), U0=max(u,v). The combined unpaid weight of the first two is min(a+b,1). For label 3 with price z>0 the two eligible predecessors give unpaid weight
\[
 z\min(u/z,1)\min(v/z,1)\le m.
\]
This follows since the bracket with two normalized probabilities t_1,t_2 is z(t_1+t_2-t_1t_2), and the complement probabilities are min(u/z,1),min(v/z,1). At z=0 unpaid weight is zero.

For label 4 of price z>0, if there are only two eligible predecessors its unpaid weight is likewise <=m. If there are three, put f_i=min((1-v_i)/z,1). Its unpaid weight equals
\[
 z[(1-f_1)(1-f_2)(1-f_3)+f_1f_2f_3].
\]
This expression is affine in f_3, hence at most z max((1-f_1)(1-f_2),f_1f_2). If z<=U0, this is <=U0. Otherwise it is at most the maximum of uv/z and z-u-v+uv/z. The former is <=m, and the latter is increasing for z>=U0, hence at most 1-u-v+uv=ab. Thus the unpaid fourth weight is <=max(U0,ab) in all cases. Finally,
\[
 m+\max(U0,ab)\le \max(2-a-b,1)
\]
because m+U0=2-a-b and m+ab<=1. The combined unpaid weight of all four is therefore at most
\[
 \min(a+b,1)+\max(2-a-b,1)=2 .
\]
This establishes G_0>=sum v_i-2, and with nonnegativity proves (5). □

We stress the difference from a construction requiring four total prime factors: the lemma applies to the *priced* projection only. Every source multiplicity arising from the omitted unpriced factors will be counted in the arithmetic transfer.

## 4. Uniform arithmetic transfer of the signed polynomial

Fix small c>0, set eta=sqrt(c)<1/5, U=M^c, h(v) the full U-smooth part, s_h=Z(h), and keep profiles h<=M^(eta/2). Let Q0=Q intersect (U,M^(1-eta)]. Give these primes the costs x_p=log p/((1-eta) log M) and prices w_p=z_p. Define
\[
 G(v)=1_{h(v)\le M^{\eta/2},\ s_h<1}\,G_{s_h}
                 (\{q\in Q_0:q\mid v\}).
\]
Here the active external occurrences in G use first prices, also on targets with very high powers. The capped true load dominates those prices. Lemma 1 shows G(v)<=F(Z(v)) on each unsaturated profile; elsewhere it is zero. Therefore the sum of G on I is at most the actual unsaturated penalty P_unsat(Z).

We use the standard dimension-one sieve fundamental lemma on exact profiles, as in the preceding reports. For each d that occurs as a monomial in (3), d is a product of at most three distinct external primes and d<=M^(1-eta). The exact count of h-profile d-multiples equals the U-rough count on the quotient interval of length H=M/(hd)>=M^(eta/2). Choose the sieve level M^(eta/4), so the sieve parameter is eta/(4c), and each divisibility remainder has absolute value at most one. The resulting estimate, on either J or I, is
\[
 (1+O(e^{-\eta/(C c)})+o_c(1))\frac{M V_U}{hd},
 \qquad V_U=\prod_{p\le U}(1-1/p).
\]
Here C is an absolute sufficiently large constant; the absolute remainder O(M^(eta/4)) is negligible relative to H V_U, and the usual fundamental-lemma main-term error tends to zero exponentially in its parameter. This applies also for d=1. We need only choose c sufficiently small so the parameter is large. All counts are shift-uniform.

The sum of reciprocal h over U-smooth integers is exactly V_U^-1. The sum of reciprocal monomial moduli d is bounded by K+K²/2+K³/6. Since coefficients in (3) have magnitude <=1, summing the absolute count discrepancies proves
\[
 \left|\sum_{I}G-\sum_{J}G\right|
 \le O_K(e^{-\eta/(C c)})M+o_c(M).                       \tag{6}
\]
This is a signed comparison: negative coefficients are transferred with the same absolute error bound, not by applying a one-sided sieve estimate to them. The sums include every multiple with the exact small profile, including all possible unpriced cofactors. No count of distinct labels substitutes for their actual multiplicities.

On saturated profiles s_h>=1 use a separate linear payment. The full profile bank and all single-prime banks q<=M^(1-eta), q>U have the same relative estimate; an externally squarefree canonical row has at most one remaining external prime (eta<1/2), of price <=1. Its excess over two is bounded by s_h-1 plus the sum of included external prices, a pointwise lower bound on the target hinge on that profile. Sum actual source multiplicities and absorb the relative error via (1). Equivalently, the same linear expression transfers on all J and is nonnegative on each saturated canonical row. This yields
\[
 \sum_{a\in A:s_h\ge1}Z(a)-P_{\rm sat}(Z)
 \le2|\{a\in A:s_h\ge1\}|+e_K(c)M+o_c(M).              \tag{7}
\]
To justify source exceptions in (7), the canonical full U-smooth part satisfies E_J h^{1/log U}<=C0 by nonnegative divisor expansion and Mertens: the product of geometric moments has log O(1) since sum_{p<=U}log p/p=O(log U). Thus the count with h>M^(eta/2) is O(M exp(-eta/(2c))). By (1) and Jensen the aggregate Z-price is O_K(M(1+eta/c)exp(-eta/(2c))). The number of rows with an external prime square is O(M/U), and their total price is o_c(M), again by (1) or by a crude rank bound at fixed c. These exceptions are discarded only from the source. The saturated payment uses precisely the saturated part of the actual hinge, disjoint from (4),(6).

## 5. Remaining five-factor term

On J let r=r_c(v)=#{p in Q:p>U,p|v} (distinct active external bases). On a retained unsaturated canonical row with r<=4 and external squarefreeness, let D_v be the product of all its r active external primes. If D_v<=M^(1-eta), all of them are in Q0 and form a feasible subset of cost sum <=1. Lemma 2 pays the full source excess (Z-2)_+; G is nonnegative even if the row does not belong to A.

There is a small boundary error when r<=4 and D_v>M^(1-eta). Indeed the largest active external prime q then exceeds M^((1-eta)/4)>=M^(1/5). Fix the product d of its other (at most three) active external primes. The possible q lie in (M^(1-eta)/d,M/d] intersect [M^(1/5),M]. Mertens bounds the reciprocal mass of this interval by O(eta)+o(1), uniformly in d: both clipped endpoints have logarithm at least L/5 and their logarithmic difference is at most eta L. Summing reciprocal d costs at most 1+K+K²/2+K³/6. The actual number of canonical multiples is at most M/(dq) per label, so the number of these boundary rows is O_K(eta M)+o_c(M). Their excess is <=3, and G>=0 because at most four labels occur, independent of feasibility (each root has at most three predecessors). The source square exception at r<=4 also costs o_c(M). The discarded large h source price was already estimated in §4.

For r>=5, even without external squarefreeness, s_h<1 implies (Z-2)_+<=r-1, since all full base contributions are capped at one. The polynomial has only nonnegative singles/pairs and nonpositive triples with magnitude at most one, so G>=-binomial(r,3). Hence, on every such row of J and for any choice of A,
\[
 1_A(Z-2)_+-G\le r-1+\binom r3\le14\binom r5.          \tag{8}
\]
The last inequality follows from r-1<=4 binomial(r,5) and binomial(r,3)<=10 binomial(r,5) for r>=5. This estimate also accounts for any negative polynomial on J outside A; omitting that negative contribution would invalidate a global signed transfer.

Canonical floor counts give
\[
 \sum_{v\in J}\binom{r_c(v)}5\le M\mathcal M_5(c).
\]
Combine (4),(6),(8) and the boundary errors to bound the unsaturated source excess by the actual unsaturated hinge plus 14M M_5(c)+e_K(c)M+o_c(M). Add (7), which uses disjoint target profiles. This proves (2) with, for instance, e_K(c)=O_K(sqrt c+(1+1/sqrt c)exp(-1/(C' sqrt c))) for a sufficiently large absolute C'. No limit exchange with a growing rank is involved. At positive density o_c(M)=o_c(n).

The estimate is genuinely global: all label overlaps are paid by the same polynomial minorant of one target hinge. There is no addition of this lower bound to the singleton payment from the previous report.

**Corollary (improved inverse localization).** Every five-prime product <=M has a prime <=M^(1/5), so
\[
 \mathcal M_5(c)\le\frac{K^4}{24}
              \sum_{\substack{M^c<p\le M^{1/5}\\p\in Q}}\frac1p.
\]
If Phi_A(Z)>=(2+epsilon')n, then, for every sufficiently small fixed c and all sufficiently large M,
\[
 \sum_{\substack{M^c<p\le M^{1/5}\\p\in Q}}\frac1p
           \ge \frac{12\epsilon'\rho_0}{14K^4}.          \tag{9}
\]
Choose c so e_K(c)<epsilon' rho0/4 and then M so the remaining error is <=epsilon' rho0 M/4. For the fixed-floor witness the weighted mass is at least beta times the right side. This improves the exponent 1/3 of the old inverse bound to 1/5, at the expense of constants depending on K. It also proves coefficient two for any family of capped prices with bounded reciprocal active mass for which the five-prime term tends to zero in the successive limits. In particular the entire range of mixed prices supported on primes >M^(1/5), plus a small core of primes <=M^{o(1)}, is covered at fixed positive density when the support mass is bounded; the core is eventually below every fixed c.

We do not infer that all remaining overloaded source rows have rank >=5. The five-factor error is over all canonical rows, including the complement, exactly because the polynomial can be negative there. A source-only bounded significant-rank statement does not by itself control this error.

## 6. Obstruction to naive higher-order extensions

The expression (3) is not a full-rank solution. With six equal unit-price labels, all costs sufficiently small, its value at the full set with s=0 is binomial(6,2)-binomial(6,3)=-5, despite a source excess of 4. Negative values are legal for a target minorant but cannot be discarded on the canonical side.

One can extend the root Bonferroni expression by using degree-four Bonferroni on the smaller predecessor subgroup x_p<=(1-x_q)/4. Add its third-order terms minus its fourth-order terms to the degree-two formula on C_q. The new expression is still a valid lower bound for the union probability: split the events into small and other, lower-bound each union by its own Bonferroni sum, and upper-bound their intersection by all cross pairs. The extra monomials remain feasible. However this does NOT pay all five-label sources. With costs
\[
 (1,4,24,28,28)/100
\]
and unit prices, all five labels form a feasible set (total cost 17/20), and the small subgroup at each root has at most two predecessors. Thus the extra corrections are zero; all ordinary C_q contain all preceding labels. The polynomial value is 0, whereas the required excess is 3. This is an exact finite counterexample to that particular extension, not to any proposed arithmetic theorem or to coefficient two.

Another natural proposal is to take the exact multilinear expansion of min(sum w,2) on the Boolean cube, and delete all monomials of cost greater than one. This fails even for five labels with costs (1/15,7/30,1/3,1/10,1/3) and prices (7/10,4/5,4/5,1/2,7/10). At the full set of cost 16/15 the truncated polynomial equals 3/5, below min(sum w,1)=1. The exact rational values were checked in Wolfram. Neither obstruction is a counterexample to the more flexible certificate problem below.

## 7. A sufficient finite combinatorial problem for the whole dense regime

The preceding transfer suggests the following precise open statement. It removes all arithmetic quantities, including n, M and shifts, from the remaining certificate problem.

**Uniform feasible-monomial conjecture.** There exists an absolute C>=1 such that for every finite label set P, costs x_p in (0,1], prices w_p in [0,1], and core s in [0,1), there are real coefficients a_D indexed by the subsets D with sum_{p in D}x_p<=1, with a_empty=0 and |a_D|<=C^{|D|}, for which
\[
 G_s(B)=\sum_{D\subset B}a_D
 \le(s+\sum_{p\in B}w_p-1)_+
                  \quad\text{for every }B\subseteq P,   \tag{10}
\]
\[
 G_s(B)\ge(s+\sum_{p\in B}w_p-2)_+
                  \quad\text{for every feasible }B.     \tag{11}
\]
Only feasible D occur in the sum; the subset notation includes equality. For fixed input these are ordinary finite linear inequalities. The coefficient control is essential for passing to growing supports, not part of a claim proved by testing feasibility of small linear programs. This formulation is a sufficient condition; we do not assert it is necessary for the original problem.

**Conditional theorem.** If (10)–(11) hold with the indicated absolute C, then the dense capped dual coefficient two follows uniformly for each fixed rho0>0 and all supports of reciprocal mass <=K.

Proof. Use the same exact small-profile decomposition and cutoff Q0 as §4. For each retained unsaturated h choose the polynomial (10)–(11) for its s_h and costs log p/((1-eta)log M). For each feasible monomial d the quotient length remains >=M^(eta/2), so the same two-sided sieve comparison applies. The sum of coefficient magnitudes weighted by 1/d is at most
\[
 \sum_D C^{|D|}/\prod_{p\in D}p
 \le\prod_{p\in Q_0}(1+C/p)\le e^{CK}.
\]
Thus (6) holds with an error depending only on C,K,c; neither the number of labels nor their feasible rank multiplies the error. Inequality (10) bounds the sum on I by the actual unsaturated hinge, however large target rank may be.

On J restrict to moderate h and external squarefreeness, with negligible source and polynomial errors: for fixed c the canonical external rank is <=1/c and the polynomial norm on a row is <=(1+C)^{r_c}, so the O(M/U) square exception costs o_c(M). If the full priced external product <=M^(1-eta), the row is feasible and (11) pays its excess while also ensuring nonnegative polynomial outside A. On all other rows the absolute error is at most r_c+(1+C)^{r_c}+1. For any fixed R, rows with r_c<=R and active product >M^(1-eta) have total count O_{K,R}(eta M)+o_c(M) by the largest-prime argument in §5 (use lower endpoint M^((1-eta)/R)). The error per such row is at most R+(1+C)^R+1. For r_c>R, the expectation on J of the error tends to zero as R→infinity uniformly in M,c by the exponential moment (1), using a fixed exponent larger than log(1+C). The tail of the discarded smooth core on the source is controlled as before; no polynomial is used on those profiles, so no negative polynomial there needs transferring.

Fix a desired positive gap and first choose R large to make the canonical rank-tail loss smaller than that gap times rho0/10; then choose c small with eta=sqrt c to make all boundary, core and sieve errors smaller than another fixed fraction; finally take M large. This proves there is no fixed-gap witness with bounded mass K. The saturated part is handled independently by (7). Applying the previous fixed-floor reduction to any alleged counterexample of density >=rho0 proves the desired original dense dual inequality, if the conjecture holds. □

At fixed positive density the ordinary integer transition is then immediate by the unit-cost slack LP: its capped-price dual is Phi_A(X), at most pi(M)=o(n) fractional target variables occur at a vertex, and remaining integer valuation deficits after rounding up can be repaired within the paid slacks using the full interval capacity. Alternatively use the ordinary covering relaxation and the price cap at one. This is an ordinary-product argument, not an assertion of equivalence to level cover. With the preceding disappearing-density results and Denis's independent sparse theorem, the conditional conclusion would be the universal g(n)<=(2+o(1))n. A subsequence of any fixed-gap counterexamples has a density limit in [0,1]; limit zero is covered by the earlier results (conditional on their proofs), limit positive by the conditional theorem, so no density gap would be left. Neither the conjecture nor its required uniform coefficient bound is established here.

## 8. Finite computational tests and limitations

The exact Wolfram program verify_708_four_factor_polynomial.wl tested all 5,000 grid configurations for the four-label inequality (both admissible choices of predecessor set at label four), 462 sorted probability multisets for the union minorant, and the exact rank-five failure of the nested higher-order extension. Output:
{5000, True, 462, True, 17/20, 0, 3}.
A separate Wolfram run checked the earlier min-correction formula and truncated Möbius obstruction; the raw run emitted an undefined-symbol warning for a pattern variable, but returned the exact tuple {1000,True,462,True,3/5,1,16/15,-5}. Those checks are recorded separately in the verification text; the analytic inequalities are proved above without depending on the solver.

The Python/SciPy program verify_708_feasible_polynomial_lp.py explored (10)–(11) without a uniform coefficient bound for 100 deterministic random rational instances, 25 each at 5,6,8,10 abstract labels. HiGHS is used only to discover coefficients. Each returned coefficient was reconstructed as a rational with denominator <=10^6, and every inequality over all Boolean subsets was rechecked by integer zeta transform with a common denominator. All 100 certificates passed. The largest absolute coefficient (after dividing the integer tenths scale back to price units) observed in the four groups was respectively 31/10,49/10,19/10,6/5. These are observed coefficients, not optimal norms or a proof of a uniform bound. The test uses abstract label costs, not computations of g(9) or g(10), actual interval instances, or an exhaustive check of all possible costs/prices. No asymptotic proof follows from this sample.

## 9. Status and relation to independent work

Denis's PRICE_AND_INVERSE.md explicitly gives a signed polynomial for a particular two-price rank-three model and rational finite certificates on small label sets; the present work extends the analytic minorant to arbitrary fractional prices, nonzero core and all four-label feasible profiles by the product correction in (3). It also supplies the signed arithmetic transfer, with its negative-complement error accounted for, under bounded active mass. No literature priority or independent review of the earlier proof chain is claimed.

| Result | Status |
|---|---|
| Pointwise polynomial (4), all target subsets | Proved directly |
| Four-label compensation (5), arbitrary fractional prices and core | Proved directly |
| Global signed transfer (2), five-factor error | Analytic proof using standard sieve and stated setup |
| Inverse localization at exponent 1/5 | Proved by (2), conditional on prior fixed-floor reduction for original gap witnesses |
| Nested higher-order and truncated Möbius proposals | Refuted by exact finite examples |
| Uniform feasible-monomial conjecture (10)–(11) | OPEN; 100 finite rational tests are not a proof |
| Dense theorem from the conjecture | Conditional implication proved |
| Universal dual and universal ordinary product bound | OPEN |

The previously established vanishing-density synthesis is not repeated or independently audited here. The independent dense threshold remains a separate prior result; it has not been replayed. Stage four and stage five remain open. No changes to Denis's repository, no computations of finite g(9),g(10), and no Lean formalization were made.
