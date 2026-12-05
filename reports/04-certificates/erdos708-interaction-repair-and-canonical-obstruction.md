# Interaction-graph repair and exact pair compensation: a low-load audit

30 November 2026. Continuation of [XOR compensation](erdos708-xor-compensation-and-low-load.md). **Stage 4 remains OPEN.** This run does not establish (M), the required full canonical robust inequality (R), or the universal capped dual coefficient two. It establishes a simultaneous correction of isolated negative singleton terms for arbitrary finite threshold complexes, a different polynomial with exact compensation of every feasible one- and two-label face and a quantitative higher-order error, and an arithmetic obstruction to paying all raw XOR/linear negative terms from their own signed reserves and the source-selection slack. A tempting iterative extension of the repair is explicitly refuted. We also check the distinction between ordinary cover and the capped-price dual when combining the independent density results. No work on stage 5 or finite g(9),g(10) is undertaken.

## 1. Setup and inputs

Let P be a finite label set, 0<x_i<=1 its costs, K={D:sum_{i in D}x_i<=1}, 0<=w_i<=1 the prices, and W(B)=sum_{i in B}w_i. Set U(B)=(W(B)-1)_+, L(B)=(W(B)-2)_+. We work first with core zero; the exact normalization of a core 0<=s<1 is recalled in §4. Let A be the ordered upper union sieve from [moment duality, §3](erdos708-feasible-monomial-moment-duality.md), with increasing cost order and a fixed tie-breaking order, as audited in [XOR compensation, §§1–3](erdos708-xor-compensation-and-low-load.md). At an even node D of the descending expansion discard the node if x(D)+x_min(D)>1; odd nodes are expanded. The monomial coefficient a_D of A is (-1)^(|D|-1) on an expanded nonempty node and zero otherwise. On every Boolean mask A>=1_{nonempty}; on a feasible mask 1_{nonempty}<=A<=min(|B|,2). All monomials are feasible. Let P_w(B)=E A(T intersect B), where T retains labels independently with probabilities w_i, and write v_i=w_i(1-w_i). The binary rounding polynomial
\[
 G_0=W-P_w
\]
satisfies G_0>=L on K, since P_w<=min(W,2) on K. On all masks G_0-U<=J_1, where
\[
 J_1=\min(W,1)-1+\prod_{i\in B}(1-w_i)\le\tfrac12\sum_{i\in B}v_i .
\]
This is the prior variance estimate. We use the prior XOR certificate and its exact signed residual as inputs; we do not repeat or assume the missing compensation. The usual Möbius moment equivalence and robust LP (R) are in the earlier reports.

A targeted literature search through Undermind returned Prekopa, *Boole-Bonferroni Inequalities and Linear Programming* (1988), https://doi.org/10.1287/OPRE.36.1.145 ; Richert, *Selberg's sieve with weights* (1969), https://doi.org/10.1112/S0025579300004563 ; Granville, Koukoulopoulos and Maynard, *Sieve weights and their smoothings* (2016), https://doi.org/10.24033/asens.2478 ; and Matomaki and Zuniga-Alterman, *Weighted sieves with switching*, https://doi.org/10.1017/S0305004125000258 . These metadata/abstracts concern related LP or sieve methods, but we did not find a theorem in the search results implying (M). No claim of literature priority or exhaustive full-text audit is made. The arguments below are independent of these literature results, apart from the stated previous research and the standard fundamental lemma used in arithmetic transfer.

## 2. A simultaneous isolation repair

Define an interaction graph E by the expanded pairs of the upper sieve:
\[
 \{p,q\}\in E,\quad p<q,\qquad x_q+2x_p\le1.              \tag{1}
\]
Every nonempty monomial of A of degree at least two is a clique in this graph. Indeed the largest two labels q,p of an expanded D must pass the even-suffix test, and the same inequality holds for every smaller ordered pair. Consequently G_0, the prior linear-variance certificate, and the prior XOR certificate all have clique-supported higher monomials. (Only the absence of a monomial crossing an isolated vertex is needed.)

**Lemma 1 (isolation repair).** Suppose G is any feasible polynomial with zero constant, G<=U on every target subset, and every nonzero higher monomial involving i also involves a neighbor of i in a graph E of feasible pairs. Let g_i=G({i})<=0. For each vertex i let N(i) be its graph neighbors, R_i=1-x_i. Use the ordered upper union sieve A_i on N(i) at budget R_i, and put
\[
 Q_i(B)=1_{\{i\in B\}}\,[1-A_i(B\cap N(i))].
\]
If N(i) is empty take A_i=0. Individual neighbor costs are at most R_i, so the upper sieve is applicable. For ANY choices 0<=gamma_i<=-g_i, the SINGLE polynomial
\[
 G^{\rm iso}(B)=G(B)+\sum_i\gamma_i Q_i(B)               \tag{2}
\]
is again a pointwise target minorant supported on feasible monomials.

Proof. Each monomial y_i times a monomial of A_i has total cost at most x_i+R_i=1. Let S be the vertices isolated in the graph induced by B, and C=B\\S. No higher monomial evaluated at B involves S. Thus G(B)=G(C)+sum_{i in S}g_i. For i in S, Q_i(B)=1; for other present i, A_i>=1, so Q_i(B)<=0. It follows simultaneously for all the corrections that
\[
 G^{\rm iso}(B)\le G(C)+\sum_{i\in S}(g_i+\gamma_i)
                 \le U(C)\le U(B).
\]
No additional independent lower bound on the same target hinge has been used. □

On a feasible B, each B intersect N(i) is a feasible subset at budget R_i if i in B. Its A_i value is 0 for an empty subset, 1 or 2 otherwise. Hence (2) adds gamma_i at an isolated present vertex, changes nothing at nonisolated vertices with A_i=1, and subtracts gamma_i only when their exact neighbor set is critical with A_i=2. The latter is a genuine boundary effect and is not discarded. In particular with gamma_i=-g_i the singleton value is exactly zero. For graph (1), any feasible B of cardinality at least three has its smallest label adjacent to every other label (use the third label as a cost spare). Thus all its vertices are nonisolated. A feasible pair can be nonadjacent, in which case both singleton terms are repaired exactly. This is a global valid correction for arbitrary rank, not a proof of nonnegativity on every feasible B.

For the XOR polynomial g_i=-v_i; for the earlier linear correction g_i=-v_i/2. Their original coefficient magnitudes are at most 3/2. For each monomial D of degree k>=2, the sum of corrections to its coefficient has absolute value at most sum_{i in D} gamma_i<=k/4 (each root contributes at most one signed sieve term). Consequently coefficient base 3 suffices. For a nonnegative source measure mu on K, the choice
\[
 \gamma_i=(-g_i)\,1_{\{\sum_B\mu(B)Q_i(B)>0\}}
\]
maximizes its expectation among these independently adjustable corrections. The resulting signed source deficit decreases by exactly
\[
 \sum_i(-g_i)\,[\sum_B\mu(B)Q_i(B)]_+ .                 \tag{3}
\]
This is a simultaneous optimization, not a sum of separate uses of the target penalty. One can choose A_i separately at each vertex from any upper union polynomials with the same support budget, including the trivial sum of neighbor indicators. For the latter the improvement in (3) is at least the expression with Q_i expectation equal to
\[
 m_\mu(i)-\sum_{j\in N(i)}m_\mu(ij).
\]
The full optimum over upper union polynomials at each vertex is a finite LP, but its universal value is not asserted here. This local optimization never worsens the original canonical signed residual if zero correction is also allowed.

## 3. Exact pair correction without a singleton loss

The isolation argument suggests a sharper construction which uses the exact two-label Jensen error rather than a linear variance correction. Define
\[
 j_{pq}=\min\{w_pw_q,(1-w_p)(1-w_q)\},\qquad \{p,q\}\in E .
\]
This is nonnegative, at most 1/4, and at most min(v_p,v_q). The last two assertions follow by splitting into w_p+w_q<=1 and >=1. Define
\[
 \boxed{G_2(B)=W(B)-P_w(B)-
                   \sum_{\{p,q\}\in E,\ p,q\in B}j_{pq}.}       \tag{4}
\]

**Theorem 2.** G_2<=U on every target subset. On each feasible mask of size at most two it is nonnegative, so G_2>=L there. All its monomials are feasible, the constant and singleton coefficients vanish, and every coefficient has magnitude <=1. For all feasible B,
\[
 L(B)-G_2(B)
 \le \sum_{\substack{D\subseteq B\\ |D|=3}}
                   \sum_{\substack{e\subset D\\e\in E}} j_e .   \tag{5}
\]

Proof. The upper union expansion, stopped just after its expanded pair nodes, has
\[
 A(S)\ge |S|-\#\{e\in E:e\subseteq S\}
\]
for every S. In fact the remaining terms at triple nodes are nonnegative signed exact-node functions; discarding later negative nodes only increases their total. Average under independent thinning to obtain G_0(B)<=sum_{e subset B,e in E}w_pw_q. We also have G_0-U<=J_1<=prod_B(1-w_i) when W(B)>=1. If B contains an expanded edge with w_p+w_q>=1, the correction in (4) includes j_pq=(1-w_p)(1-w_q)>=prod_B(1-w_i)>=G_0-U. Otherwise every expanded edge in B has j_pq=w_pw_q, so (4) is at most zero. This proves the pointwise upper bound for arbitrary target ranks.

On a singleton G_2=0. On a pair not in E the polynomial is zero; on a pair in E it equals w_pw_q-j_pq=(w_p+w_q-1)_+. Since the two weights are at most one, L is zero on all these faces. Every degree-two coefficient of (4) is this hinge or zero, and higher coefficients are unchanged from G_0, establishing the claimed norm. On any feasible B, G_0>=L as in §1, so L-G_2<=sum of its j_e. If |B|>=3 each edge contained in B occurs in exactly |B|-2 triples. This gives (5) for large masks and the exact payment just proved gives it for smaller masks. □

In particular for arbitrary finite nonnegative mu supported on K and arbitrary nu>=0, with m_lambda(D)=sum_{B containing D}lambda(B),
\[
 \boxed{
 \sum_B\mu(B)L(B)\le
 \sum_B\nu(B)U(B)+
 \sum_{\emptyset\ne D\in K}|m_\mu(D)-m_\nu(D)|
 +\sum_{\substack{D\in K\\ |D|=3}}m_\mu(D)
                   \sum_{\substack{e\subset D\\e\in E}}j_e .}   \tag{6}
\]
This follows by transferring the single polynomial (4) and using (5); coefficient base 1 suffices. The exact signed residual is
\[
 E_2(B)=P_w(B)-\min(W(B),2)+\sum_{e\subset B,e\in E}j_e.
\]
Use that signed expression instead of the right side of (5) when optimizing the canonical mean. In contrast to the earlier variance correction the new correction has no negative singleton term and is exact on every feasible pair. It is not claimed to dominate the earlier four-factor theorem (which has a different and sometimes smaller error); nor does it retain the XOR theorem's full overloaded-face payment. For example take five equal costs 1/10 and prices 1/2. On their full feasible set the original upper sieve is exact on every submask; P_w=31/32, W=5/2, and all ten pair corrections are 1/4. Thus G_2=-31/32, whereas L=1/2. This is a strict counterexample to the universal exactness of (4), not to (M).

## 4. Core and arithmetic transfer

For a core 0<=s<1 put d=1-s, u_i=min(w_i/d,1), b_i=(w_i-d)_+. The exact earlier identities give
\[
 (s+W-1)_+=\sum_{i\in B}b_i+d(\sum_{i\in B}u_i-1)_+,
 \quad
 (s+W-2)_+\le \sum_{i\in B}b_i+d(\sum_{i\in B}u_i-2)_+.
\]
Thus any zero-core minorant G of this report lifts by sum b_i+dG(B;u). Its signed residual is bounded above by d times its zero-core residual, with the additional nonnegative core slack subtracted (see XOR report §3). For (4), the coefficient magnitude remains <=1, including the b_i singleton coefficients. Also
\[
 d j_{pq}(u)\le \min\{w_p(1-w_p),w_q(1-w_q)\}
\]
by j<=min(u_p(1-u_p),u_q(1-u_q)) and the earlier bound d u_i(1-u_i)<=w_i(1-w_i). Consequently (6) works with the core and this larger, core-independent edge weight.

Let Z(v)=sum_p min(z_p v_p(v),1) be a capped witness, rho=n/M>=rho0>0, and assume its active support Q has reciprocal mass <=K0. The earlier fixed-gap price-floor reduction supplies bounded mass for a possible counterexample after changing the capped price vector; we do not claim every original optimizer has that property. Use U_cut=M^c, eta=sqrt(c), exact smooth cores h<=M^(eta/2), unsaturated core prices s_h<1, external Q0=Q intersect (U_cut,M^(1-eta)], and costs log p/((1-eta)log M). Let mu_h count ALL canonical rows with exact core, external squarefreeness, and active external product <=M^(1-eta). The previous signed transfer estimates apply to the polynomials of §§2–3:

* Each monomial d' has d'<=M^(1-eta), so the exact-profile quotient length M/(h d') is >=M^(eta/2). The dimension-one fundamental lemma gives counts on both intervals (1+O(exp(-eta/(C c)))+o_c(1))M V_U/(h d'), uniformly over shifts. The signed reciprocal coefficient norm is <=exp(3K0); summing cores uses V_U sum_{h smooth}1/h=1.
* The canonical rank has uniformly bounded exponential moments E exp(t r_Q)<=exp((e^t-1)K0) for every fixed t, by positive divisor expansion. Thus r_Q+4^r_Q is uniformly integrable. With rank cutoff R0 fixed, the boundary rows (active product>M^(1-eta)) have mass O_{K0,R0}(eta M)+o_c(M) by fixing all but the largest prime and Mertens. External squares have count O(M/U_cut); large smooth cores have count O(M exp(-eta/(2c))) by the earlier Rankin bound. The discarded source load and possible negative canonical polynomial values are controlled by the rank-tail argument; no target rows are discarded. First choose R0, then c, then M.
* Saturated profiles use their own separate linear payment as in dense-signed-four-factor.md §4. Unsaturated profiles use only one chosen polynomial for each h.

In particular put
\[
 \mathcal T(c)=
 \sum_{\substack{p<q<r\in Q,\ p>M^c\\pqr\le M}}
 \frac{1}{pqr}
 \sum_{\substack{\{i,j\}\subset\{p,q,r\}\\i<j,\ i^2j\le M}}
 \min\{z_i(1-z_i),z_j(1-z_j)\}.
\]
Using (5) on retained rows and the canonical floor count for each triple, the arithmetic inequality
\[
 \boxed{\Phi_A(Z)\le2n+M\mathcal T(c)+e_{K0}(c)M+o_c(M)}
                                                               \tag{7}
\]
follows. Here e_{K0}(c)→0 as c→0 and the errors are uniform in the allowed vectors, A and positive shifts. It is an alternative bound, not a lower penalty to add to that of previous reports. In particular \mathcal T(c)<= (3/4) times the third reciprocal elementary symmetric sum, and more strongly it counts only genuine interacting fractional pairs with a feasible third factor. For small external reciprocal mass lambda the error is O(lambda^3 M), rather than the linear variance error. The earlier four-factor bound has order five in mass, so (7) is not uniformly stronger; its interest is the exact pair correction and price-dependent interaction restriction. No vanishing of \mathcal T for arbitrary gap witnesses is proved.

More generally in equation (14) of the XOR report take the minimum over the two repaired certificates (2), G_2, and the earlier alternatives. Replace each repaired XOR or linear aggregate residual by its exact original aggregate residual minus (3), with core normalization. The source-selection slack S_A is then subtracted ONCE. This is a rigorously valid improvement to that particular optimization, because a single minorant is selected at each exact h. It is not the desired proof that the resulting total is o(n).

## 5. A canonical obstruction to raw XOR/linear reserve compensation

We now rule out the assertion that the *unmodified* XOR and linear signed residuals can always be absorbed by their negative high-load reserves and S_A, even when the canonical source is an actual positive-density positive dual witness. This is an obstruction to that assertion, not to the full earlier minimum including other polynomials, nor to (M) or the capped dual theorem.

Take a=21/100, b=213/1000, and Q={p:M^a<p<=M^b}; put z_p=w=3/4 on Q and zero elsewhere. Write lambda=log(b/a)>0. Then lambda<1/70<1/25 by log(1+t)<t; also 4b<1<5a. Let r(v)=# {p in Q:p|v}. Every canonical row has r<=4. Mertens and floor counting (products of up to four selected primes are <=M^(4b), so the total floor error is o(M)) give
\[
 E_J r=\lambda+o(1),\qquad
 E_J\binom r2=\lambda^2/2+o(1),\qquad
 E_J\binom r3=\lambda^3/6+o(1).
\]
Repeated-prime tuple corrections cost O(M^-a) in the reciprocal sums. The full capped load agrees with wr except at O(M^{1-a}) canonical rows with a square of an active prime, with bounded load. In particular the overloaded rows are exactly those with r>=3. Choose I=J=[1,M], so its actual capped penalty P satisfies P/M<=w lambda^2+o(1): no penalty on rank 0 or 1, and r<=2 binom(r,2) on ranks at least two. There are at least M(lambda-lambda²)+o(M) squarefree-in-Q singleton rows, since r1 count is bounded below by E r-2E binom(r,2). Take A to consist of every overloaded row, together with floor(P/w)+1 of those singleton rows and, if necessary, the row M. For large M enough such singletons exist. This A has positive density: the fraction of rank>=3 rows is >=(lambda³/6+o(1))/4, because r<=4. Its density is small and less than .392; a subsequence has positive limiting density. Its actual Phi_A(Z)>0 by choice of singleton demand. Moreover all overloaded rows were included, and the exact full source-selection slack obeys
\[
 S_A/M\le(2-w)\lambda^2+o(1)=5\lambda^2/4+o(1).
\]
Adding M costs at most two in this inequality.

For sufficiently small c, all active labels are in the external band and every small core has price zero. The retained external product cutoff loses no full active label set (4b<1-eta); square and large-core exceptions vanish in the successive limits by the usual estimates. On singleton masks the raw XOR residual is v=w(1-w)=3/16 and the raw linear residual is v/2=3/32. On feasible masks of rank>=2 each signed residual is >=-2, since their averaged upper-union terms are nonnegative. Empty masks have zero residual. The minimum of the two aggregate residuals on any h is at least the sum of the pointwise minima. Hence, after subtracting the source-selection slack exactly once,
\[
 \liminf_{c\to0}\liminf_{M\to\infty}
 \frac1M\left(\sum_h\min(\mathcal E_{\oplus,h},
                  \mathcal E_{{\rm lin},h})-S_A\right)
 \ge \tfrac{3}{32}\lambda(\,1-25\lambda\,)>0.           \tag{8}
\]
Indeed rank-one fraction >=lambda-lambda², rank>=2 fraction <=lambda²/2, and the removed rows have negligible contributions in these limits. This proves that the raw signed reserves do not universally cancel their own low-load deficits, even for positive witnesses and the actual canonical arithmetic moments. The example is not a fixed-gap witness above 2n (and is not alleged to be). Its cost complex is uniform for small c, so the previous exact uniform certificate works; (8) does not refute choosing the full earlier family of certificates or an argument restricted to fixed-gap witnesses. It does show why a new certificate or additional extremal input is genuinely needed rather than simply asserting global cancellation of the two raw residuals.

## 6. Failure of sequential maximal-face repair

A natural extension of Lemma 1 to all feasible faces D is to use Q_D=y_D(1-A_D), with A_D the ordered upper union polynomial on all individually compatible extensions i outside D, at budget 1-x(D). Each Q_D is feasible; Q_D(D)=1, and on larger feasible masks containing D it is nonpositive. This suggests taking G initially equal to the XOR polynomial and, in increasing face rank and then increasing bitmask order, adding (L(D)-G(D))_+ Q_D. The lower inequalities on feasible faces are all repaired because later corrections cannot change a smaller face. However the target inequalities need not survive. Unlike singleton isolation, maximal feasible faces need not be disconnected components of the interaction graph.

Exact example: eight labels in increasing cost order, costs (1,1,3,6,7,7,8,10)/20 and prices (1,0,7,8,8,8,8,5)/8. At target T={1,4,5,6,7}, total cost 29/20 and W=33/8. After the above repair the polynomial equals 51/16, while U=25/8=50/16; all feasible lower inequalities hold. Thus the repair overspends by 1/16. The exact Wolfram check is supplied. This is a counterexample to this deterministic greedy rule, not to general feasible-monomial LP existence. It is also different from the earlier clipping and systematic rounding counterexamples.

## 7. Check of the density dependencies for the capped dual

This issue matters because the present requested target is Phi_A(Z), not just Phi_A(X) for linear valuation prices. Full prime-power level domination is sufficient: for any simultaneous level cover C,
\[
 \sum_A Z\le\sum_C Z,\qquad
 \Phi_A(Z)\le\sum_C Z-\sum_I(Z-1)_+\le |C|.
\]
The first inequality follows by writing each min(z_p j,1) as the sum of its nonnegative level increments. It follows that Denis's stated sparse LEVEL-cover result, [TRIPLE_TRANSFER.md](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/sparse_threshold_2026_11_26/TRIPLE_TRANSFER.md), if accepted, also bounds the capped dual, not merely the ordinary linear dual. Conversely an ordinary product cover alone cannot be used this way. For A={2,6}, M=6, I={7,...,12}, the singleton C={12} is an ordinary cover. With z_2=1 and other prices zero, Phi_A(Z)=2 but |C|=1. This is an exact logical counterexample to capped weak duality from ordinary cover, not to coefficient two.

We also read Denis's [dense proof](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/density_2026_11_26/PROOF.md) §§1–3 and [density threshold](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/density_and_gluing_2026_11_26/DENSITY_THRESHOLD.md). The stated .3920 result is an ordinary-cover theorem, so its conclusion cannot simply be substituted into a capped-price argument. However its ANALYTIC reduction to the conditional target hinge of the external presence load does extend to the capped small core, as follows.

Choose y=exp(sqrt(log M)), z=M^(1-(log M)^(-1/4)), s(v)=sum_{p<=y}min(z_p v_p(v),1), W(v)=sum_{y<p<=z}z_p 1_{p|v}, mu=sum_{y<p<=z}z_p/p. The omitted capped source contribution is o(M), by Mertens for p>z and sum_{p>y}1/p² for repeated external bases. Dropping terms on target decreases its hinge, so Phi_A(Z)<=Phi_A(s+W)+o(M). Full level domination of s+W gives
\[
 \Phi_A(s+W)\le\sum_I\min(s+W,1)-\sum_{J\\A}(s+W).
\]
Let G>=0 be any uniform lower bound on the conditional target mean of (W-1)_+ in the sense used in Denis's proof, on every exact-small-profile event with additive o(M) errors. Put x=(mu-1)_+, c_s=(s+mu-1)_+. On the profile event c_s<G, use min(s+W,1)<=s+W-(W-1)_+; on its complement use the tangent to the cap at s+mu. The bounded conditional first-moment transfer of W and total-variation profile transfer are the same as in that proof, since s is just a nonnegative function of the exact small-prime profile. On the first event s is bounded whenever G and mu are bounded (as they are for a positive witness by the earlier bounded mean estimate); elsewhere only bounded functions are transferred. Hence
\[
 \sum_I\min(s+W,1)\le
 \sum_J\big[\min(s+mu,1)-(G-c_s)_+\big]+o(M).
\]
On A the bracket is <=1. On the complement, subtracting s+W leaves mu-W-max(c_s,G)<=mu-W-max(x,G). Since E_J W=mu+o(1), this gives precisely the key dense inequality
\[
 \Phi_A(Z)/M\le \rho+E_J[1_A(W-\mu)]
                         -(1-\rho)\max(x,G)+o(1).      \tag{9}
\]
All the subsequent external-variance, price and target-hinge inequalities in that approach use only W, A and rho, not linearity of the small core. Thus the analytic substitution (9) is valid with the same profile/target estimates. To deduce the .3920 capped bound from that approach still requires accepting/replaying all those independent estimates and their exact numerical certificate; we did not replay the full certificate or independently audit all of its dependencies in this run. This is a checked adaptation of the core reduction, not a new unconditional verification of the full density threshold. The trivial full interval level bound Phi_A(Z)<=M already handles rho>=1/2.

The prior slow-disappearing-density and intermediate capped proofs, and the independent sparse theorem, are used only as previous dependencies. Conditional on their proof chains and the independent dense certificate, the remaining positive-density gap is below/approaching .3920. Without those audits the entire universal capped assertion is not established by this report. Stage 5 is outside the task and is not addressed.

## 8. Verification and status

Exact Wolfram checks:
- 40 deterministic sampled rational cost/price systems of seven abstract labels, all 128 target masks each: 5120 target checks, zero failures of (4) or (2) (using the full singleton XOR correction). All 1095 feasible profiles of size at most two passed the nonnegativity check for (4); zero failures of (5) on all feasible profiles.
- Exact greedy maximal-face repair obstruction: cost 29/20, load 33/8, value 51/16 versus hinge 25/8; every feasible lower inequality holds.
- Exact feasible five-label failure of (4): value -31/32 versus required 1/2.
- These tests supplement, but do not replace, the written analytic proofs. The second Wolfram run emitted an undefined-global-symbol warning from its pattern variable; the actual exact output and warning are recorded. The finite greedy result is an obstruction only to the specified rule.

| Claim | Status |
|---|---|
| Simultaneous isolation repair (2) and exact mean improvement (3) | PROVED |
| General exact pair-compensated target minorant (4), robust bound (6) | PROVED |
| Signed arithmetic transfer (7) and joint optimization | PROVED as deductions with the stated prior transfer inputs |
| Raw XOR/linear aggregate obstruction (8) on canonical positive witnesses | PROVED; not a fixed-gap counterexample |
| Sequential maximal-face repair | REFUTED by exact finite example |
| Capped weak dual from level cover; ordinary-cover caveat | PROVED |
| Dense core substitution (9) | PROVED with stated prior profile/target estimates; full independent dense certificate not replayed |
| General (M)/(R) with vanishing residual, universal capped dual | OPEN |
| Stage 4 | OPEN |

No independent full-chain audit or Lean verification was performed. No enumeration of g(9),g(10); no stage-5 work. No changes to the independent repository. Code and recorded outputs: ../../code/wolfram/verify_708_interaction_repair.wl and ../../results/interaction_repair_output.txt. Prior materials preserved.
