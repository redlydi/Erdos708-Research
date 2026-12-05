# XOR compensation, a unique critical suffix, and the remaining low-load obstruction

30 November 2026. Continuation of [moment projection and fractional variance](erdos708-moment-projection-and-fractional-variance.md), especially §§3–6, and [feasible-monomial moment duality](erdos708-feasible-monomial-moment-duality.md).

**Status:** the general integrated inequality (M) and the canonical robust bound (R) with vanishing error remain OPEN. The main new theorem constructs, for EVERY finite positive-cost threshold complex and every fractional price vector, a single feasible-monomial target minorant which pays the complete excess on every overloaded feasible face. Its possible positive residual is confined to feasible faces below load two. The negative values on those faces cannot simply be erased: an exact counterexample to clipping is supplied. We also obtain a joint signed arithmetic residual, a covariance-robust extension and a no-gain theorem for pairwise nonpositively correlated global rounding in the canonical average, and an extremal price reduction. These do not establish stages four or five.

## 1. Definitions and inputs

Let P be a finite label set, 0<x_i<=1 its costs, 0<=w_i<=1 its prices, and K={D:x(D)=sum_D x_i<=1}. Write W(B)=sum_B w_i. For core s in [0,1), let U_s=(s+W-1)_+, L_s=(s+W-2)_+. We seek a polynomial supported on nonempty feasible monomials G(B)=sum_{D subset B,D in K} a_D with G<=U_s everywhere and G>=L_s on K. The prior moment report proves its equivalence to (M), or the cap comparison (C), and the automatic norm C=3 for an exact certificate. We do not assume that conjecture.

We use the ordered upper Boolean-union sieve A from the prior moment report §3, and re-examine its exact error on feasible faces. It is defined by a fixed nondecreasing cost order (ties fixed). Start at each singleton and expand by adjoining strictly earlier labels. A node D of even cardinality is discarded if x(D)+x_min(D)>1; otherwise expand. Odd nodes always expand. Thus A has coefficient (-1)^(|D|-1) on an expanded node and zero otherwise. Equivalently a nonempty D contributes iff every even descending suffix E of D satisfies x(E)+x_min(E)<=1. All contributing monomials are feasible. Telescoping
\[
 T_D=(-1)^{|D|-1}y_D\prod_{i<\min D}(1-y_i)
   =(-1)^{|D|-1}y_D+\sum_{i<\min D}T_{D+i}
\]
shows that A(B)>=1_{B nonempty} for every B, because only nonpositive T_D are discarded. The sum of the singleton T_D equals the Boolean union. All coefficients are in {-1,0,1}. This is the established binary certificate, not a new binary-case theorem. The ordered sieve proof is recalled only to justify the refined error formula below.

We also use the earlier exact core normalization, prior signed arithmetic transfer with bounded active reciprocal mass, and prior cap domination and price-floor reductions. These are dependencies, not independently re-audited here. We read Denis's TWO_SPARES.md for comparison; no new use of his theorem is required for the finite results. No attempt is made to prove the refuted local threshold comparison (T).

## 2. Unique critical suffix: an exact refinement of the binary error

**Lemma 1.** On each feasible B, there exists at most one distinguished nonempty even suffix D_*(B) of its cost-ordered list such that
\[
 A(S)=1_{S\ne\emptyset}+1_{\{S=D_*(B)\}}
                  \quad\text{for all }S\subseteq B.       \tag{1}
\]
If no distinguished suffix exists, the second indicator is identically zero. D_* is the first even suffix in the descending expansion (shortest even suffix) for which x(D)+x_min(D)>1.

Proof. At any feasible S, a discarded node D has a nonzero T_D(S) only if D⊆S and min D=min S. If D were proper, an omitted element of S would cost at least x_min(D), whence x(D)+x_min(D)<=x(S)<=1, contradiction. Thus the only possible error on S is one discarded node D=S. It is discarded precisely if S is even, x(S)+x_min(S)>1, and no strictly shorter even suffix in its descending expansion was already discarded. The last requirement is essential; counting all even suffixes satisfying the cost inequality would overcount.

If S⊆B is such a discarded node, any element in B\S must have cost strictly less than x_min(S), by the same budget inequality and feasibility of B. Hence S is a suffix of B. Its descending expansion agrees with that of B until S is reached. The first even suffix with the discard condition is unique, so S=D_*(B). Conversely that first suffix, if it exists, is a discarded node and contributes one to its own profile. This proves (1), including B empty. □

In particular for any random mask T of labels, with arbitrary dependence, define
\[
 P_T(B)=\mathbb E A(T\cap B).
\]
Its monomial coefficients are those of A multiplied by Pr(D⊆T). On a feasible B,
\[
 P_T(B)=1-\Pr(T\cap B=\emptyset)+\Pr(T\cap B=D_*).
                                                               \tag{2}
\]
The last probability is defined to be zero when D_* is absent. This identifies the source error with a single exact mask event, rather than a sum of unrelated boundary losses.

## 3. XOR certificate: exact payment on all overloaded feasible faces

Take s=0 first. Let T and T' be independent random masks, each with independent Bernoulli coordinates of means w_i. Let
\[
 v_i=w_i(1-w_i),\quad V(B)=\sum_{i\in B}v_i,\quad
 \theta_i=2v_i\in[0,1/2].
\]
The symmetric difference T triangle T' is an independent-coordinate mask with means theta_i. Write P_w and P_theta for the averaged upper union polynomials (2). Define the single feasible polynomial
\[
 \boxed{G_\oplus(B)=W(B)-P_w(B)-\tfrac12 P_\theta(B).}     \tag{3}
\]
All monomials are feasible, the constant is zero, singleton coefficients are -v_i, and higher coefficients have magnitude at most 3/2 (in particular <=2^|D|).

**Target bound.** For every B, irrespective of feasibility or rank,
\[
 \boxed{G_\oplus(B)\le (W(B)-1)_+.}                       \tag{4}
\]
Indeed P_w>=1-prod_B(1-w_i), by the pointwise upper-union sieve. The excess of W-P_w over the target hinge is therefore at most
\[
 J_1(B)=\min(W(B),1)-1+\prod_B(1-w_i).
\]
The prior variance estimate gives J_1<=V/2. Also J_1<=1/e: when W>=1 the product is at most e^-W; when W<=1 use W-1+e^-W, increasing on [0,1]. The upper union sieve applied to theta yields
\[
 \tfrac12 P_\theta\ge\tfrac12(1-\prod_B(1-2v_i))
                  \ge\tfrac12(1-e^{-2V})
                  \ge\min(V/2,1/e).
\]
For the last inequality, on 0<=V<=3/4 the concave function 1-e^-2V-V is nonnegative, by its endpoints and e^(3/2)>4; for V>=3/4 use monotonicity and 3/8>1/e. Both numerical inequalities follow from the positive exponential series. This proves (4), without spending any other minorant of the same target hinge.

**Source bound.** On every feasible B,
\[
 \boxed{P_w(B)+\tfrac12 P_\theta(B)\le2.}                 \tag{5}
\]
If D_* does not exist, (2) bounds the two terms by 1 and 1/2. Otherwise put
\[
 p_0=\Pr(T\cap B=\emptyset),\qquad C=\Pr(T\cap B=D_*),
 \quad Q_0=\Pr(T\cap B=T'\cap B),
 \quad C_\theta=\Pr((T\triangle T')\cap B=D_*).
\]
The two-mask identity and independence give
\[
 Q_0\ge C^2,\qquad
 C_\theta\le (1-C)^2+2Cp_0.
\]
To see the latter, either neither of the masks equals D_* on B, or exactly one equals D_* and the other is empty. Both equal cannot produce the nonempty D_*. Hence (2) applied twice gives the sharper estimate
\[
 P_w+\tfrac12 P_\theta
 =1-p_0+C+\tfrac12(1-Q_0+C_\theta)
 \le 2-p_0(1-C)\le2 .
\]
This is the integrated compensation of the rounding correction by the actual binary slack. It is not a sum of two target payments. □

It follows from (4)–(5) that for every feasible B with W(B)>=2,
\[
 \boxed{G_\oplus(B)\ge W(B)-2=L_0(B).}                   \tag{6}
\]
No special complex structure or rank bound is used. The exact signed residual on ALL feasible faces is
\[
 E_\oplus(B)=L_0(B)-G_\oplus(B)
      =P_w(B)+\tfrac12 P_\theta(B)-\min(W(B),2).          \tag{7}
\]
It is nonpositive on overloaded faces. When there is no critical suffix and W>=2, it is at most -1/2. When there is a critical suffix and W>=2, it is at most -p_0(1-C). These negative amounts can compensate low-load deficits in an aggregate comparison.

For a general feasible B, P_w<=min(W,2), since A(S)<=min(|S|,2) on every S⊆B. Also P_theta<=sum theta_i=2V. If D_* exists, it has at least two elements, so its theta-mask probability is <=1/4; thus P_theta<=5/4 by (2). Consequently
\[
 \boxed{(E_\oplus(B))_+\le
          1_{\{W(B)<2\}}\min(V(B),5/8).}                 \tag{8}
\]
In particular the correction is bounded independently of rank, and *all* its possible positive residual is on nonoverloaded faces. This is stronger in localization than the earlier V/2 bound, though not uniformly smaller in magnitude on those low-load faces. On a singleton of fractional weight w, G_\oplus=-w(1-w), so nonnegativity on the low faces is genuinely missing.

The previous linear variance certificate has the same base W-P_w, but subtracts V/2. Retaining its exact source slack gives its signed residual
\[
 E_{\rm lin}(B)=P_w(B)+V(B)/2-\min(W(B),2).              \tag{9}
\]
Both (7) and (9) are exact, and include the slack discarded in the earlier variance upper bound. They are alternative polynomials, not independent lower bounds that may be added.

**Arbitrary core.** Use d=1-s>0, u_i=min(w_i/d,1), b_i=(w_i-d)_+. Put B_0(B)=sum_B b_i, W_u=sum_B u_i. Then W=B_0+d W_u, and
\[
 U_s=B_0+d(W_u-1)_+,\qquad
 L_s\le B_0+d(W_u-2)_+.
\]
For either zero-core polynomial define G_s=B_0+d G(B;u). The exact core slack
\[
 C_s(B)=B_0(B)+d(W_u(B)-2)_+-L_s(B)\ge0
\]
gives the signed residual L_s-G_s=d E(B;u)-C_s(B). Coefficient base 2 suffices (the singleton may have the nonnegative b_i, only when u_i=1 and its variance vanishes).

If s+W>=2, necessarily W_u>=2. Otherwise at most one u_i can equal one, so B_0<=s and s+W<=2s+d W_u<2. Thus (6) pays all overloaded feasible profiles even at nonzero core. The positive residual is bounded by d min(sum u_i(1-u_i),5/8) on s+W<2, and is zero on s+W>=2. In particular it is at most min(sum w_i(1-w_i),5/8) there, since d u_i(1-u_i)<=w_i(1-w_i).

## 4. Robust dual consequence and joint signed compensation

Let mu be any nonnegative finite measure supported on K, nu any nonnegative finite measure, and m_lambda(D)=sum_{B containing D}lambda(B). Inserting the one polynomial (3) and its normalized form proves
\[
 \sum_B\mu(B)L_s(B)\le
 \sum_B\nu(B)U_s(B)+
 \sum_{\emptyset\ne D\in K}2^{|D|}|m_\mu(D)-m_\nu(D)|
 +\sum_B\mu(B)[dE_\oplus(B;u)-C_s(B)].                 \tag{10}
\]
For matching moments the discrepancy vanishes. The signed term is essential, and can be negative. The same holds with E_lin. The bad-root polynomial of the previous report gives another valid bound with coefficient base 3 and residual R_bad. Taking the minimum of the THREE aggregate residuals, and a common coefficient base 3, gives a joint robust inequality. One chooses a single certificate for each input measure; adding their target budgets is not allowed. The robust LP (R) is at least the source excess minus this minimum. This is a new quantitative bound for (R) but does not prove its desired arbitrarily small error.

In particular, for s=0,
\[
 \mathbb E_\mu(W-2)_+
 \le\mathbb E_\nu(W-1)_+
       +\mathbb E_\mu[1_{\{W<2\}}\min(V,5/8)]
\]
when moments match, with a stronger bound (10) retaining the signed reserve. The low-load faces include the complement of the source A in the arithmetic transfer; they cannot be omitted just because L_s=0 on them.

## 5. General joint Bernoulli masks and a canonical no-gain theorem

We investigated whether dependence in a global random mask could eliminate the previous linear variance correction. For completeness, if N is ANY nonnegative integer-valued random variable of finite variance, mean m, then
\[
 0\le \mathbb E(N-1)_+-(m-1)_+\le \tfrac12\operatorname{Var}N.  \tag{11}
\]
Jensen proves the lower bound. If m<=1, use (N-1)_+<=N(N-1)/2, whose expectation is (Var N+m²-m)/2<=Var N/2. For 1<=m<=2, subtract m-1 to get at most Var N/2+(m-1)(m-2)/2. For m>=2, the difference equals Pr(N=0)<=Var N/m²<=Var N/2. Thus independence is unnecessary for this estimate.

Let T be a global random mask with marginal probabilities w_i and off-diagonal covariances gamma_ij<=0. Define
\[
 D_K(B)=\tfrac12\sum_{i\in B}v_i+
        \sum_{\substack{i<j,\ i,j\in B\\\{i,j\}\in K}}\gamma_{ij}.
\]
Dropping negative covariance terms of infeasible pairs makes D_K>=Var(|T∩B|)/2 everywhere, with equality on feasible B. The polynomial
\[
 G_{\rm cov}=W-\mathbb E A(T\cap B)-D_K
\]
is therefore a target minorant by (11), and has exact source residual
\(\mathbb E A(T\cap B)+D_K(B)-\min(W,2)\). The coefficient magnitude is <=1+1/4 for pairs, <=1 elsewhere (use |gamma_ij|<=1/4). The same core normalization applies. This permits pairwise-dependent rounding on arbitrary threshold complexes, but its canonical averaged gain is restricted as follows.

**Direct covariance obstruction.** Suppose labels are external primes p>U_cut, Q their support, sum_Q 1/p<=K0. On J=[1,M], the count of multiples of pq is <=M/(pq). For any subset of canonical rows, the reduction in the variance correction from nonpositive covariances is bounded by
\[
 M\sum_{p<q}\frac{-\gamma_{pq}}{pq}
 \le \frac M2\sum_p\frac{v_p}{p^2}
 \le \frac{MK_0}{8U_{\rm cut}}.
                                                               \tag{12}
\]
The central inequality is positivity of Var(sum_p 1_{p∈T}/p). With exact moderate small core h, the same argument applies with factor O(M V_U/h) in place of M for feasible pairs: the uniform upper profile sieve bounds their multiplicities by O(M V_U/(hpq)). Summing over cores uses V_U sum_{h smooth}1/h=1. This works even if each core chooses its own mask law. Thus pairwise-negative covariance correction alone cannot produce a macroscopic gain.

**Stronger canonical no-gain statement.** In the signed transfer setting of the previous report, even the canonical expectation of the *binary polynomial part* P_T is asymptotically unchanged by arbitrary global nonpositively correlated mask laws, relative to independent thinning with the same marginals. More precisely, for fixed c>0 and eta=sqrt(c), Q0⊆(M^c,M^(1-eta)], sum_{p∈Q0}1/p<=K0, let x_p=log p/((1-eta)log M). If a_D are the ordered upper union sieve coefficients on this threshold complex, then uniformly over all such Q0, marginals and pairwise nonpositively correlated mask laws,
\[
 \sum_{\emptyset\ne D\in K}
   \frac{a_D}{\prod_{p\in D}p}
   \left(\Pr(D\subseteq T)-\prod_{p\in D}w_p\right)=o_{c,K_0}(1). \tag{13}
\]

Proof. The rank k of a feasible monomial is bounded by 1/c at fixed c. Its coefficient is a symmetric bounded kernel of the sorted log costs: for every even j<=k, the sum of the j largest costs plus their smallest must be <=1, otherwise the coefficient is zero; if all pass, it is (-1)^(k-1). This is the descending-expansion condition of §1. Partition the cost interval [c/(1-eta),1] into finitely many bins of length at most delta>0. Replacing costs by bin representatives changes the kernel only where one of its linear inequalities lies within (k+1)delta of its boundary. Sorting causes no discontinuity in these sums; equivalently take a union over finitely many coordinate orders. Fix all but one coordinate of positive coefficient in the relevant inequality (coefficient one or two). The remaining cost lies in an interval of length O_k(delta). Mertens' estimate for reciprocal primes, with exponents bounded below by c, bounds its reciprocal mass by O_{c,k}(delta)+o_c(1), uniformly over interval endpoints. Summing other coordinates with total mass <=K0 and the finite union over orders bounds the total exceptional tuple mass by O_{c,k,K0}(delta)+o_c(1). Tuples with repeated labels have reciprocal mass O_{k,K0}(M^-c), by sum 1/p²<=K0 M^-c.

For each bin J_b let Y_b=sum_{p in bin} 1_{p∈T}/p. Its mean is the deterministic sum of w_p/p in that bin, and Var Y_b<=sum_{p in bin}v_p/p²<=K0 M^-c/4, using nonpositive covariance. Also 0<=Y_b<=K0. For every fixed tuple of bins, telescoping the product and using Cauchy-Schwarz shows that E product Y_b differs from the product of means by at most k K0^(k-1) sqrt(K0 M^-c/4). The same holds for independent thinning. Thus all binwise-constant kernel sums agree up to o(1) as M→infinity at fixed c,delta, after excluding repeated tuples and dividing ordered tuples by k!. Sum over the finitely many k and bins, then take delta→0. This proves (13), with uniform errors; no assumption on higher mask moments or the target interval is needed. □

To apply (13) on J with exact moderate core h, the two-sided fundamental lemma from the previous signed report gives the count for a monomial d=prod p as
\[
 (1+O(e^{-\eta/(C_0c)})+o_c(1))M V_U/(hd)
\]
uniformly for d<=M^(1-eta), h<=M^(eta/2). The absolute reciprocal coefficient sum of A is <=exp(K0). Therefore the difference of the summed binary parts for the two mask choices is O_{K0}(e^(-eta/(C0 c)))M+o_{c,K0}(M), uniformly even when the mask law and marginals depend on h. Sum h using the same Euler product identity. Boundary rows, external squares and large smooth cores can be treated by the same canonical exponential rank and boundary bounds used for the earlier signed transfer (details in §7 below); both polynomials have a uniform exponential coefficient bound. Combining with (12), in the successive limits M→infinity, c→0, such dependent masks provide no macroscopic improvement of the previous *linear-variance-corrected canonical certificate*. This does NOT rule out positive covariances, subset-dependent rounding, or a new nonlinear correction such as (3). It also does not assert comparison of the two polynomial values at each target point.

## 6. Extremal prices and two exact obstructions

**Price-vertex reduction.** Fix any putative counterexample pair of matching laws mu,nu on a finite threshold complex, and take core zero. The gap
\[
 \Delta(w)=\mathbb E_\mu(W-2)_+-\mathbb E_\nu(W-1)_+
\]
is convex on every closed cell of the cube [0,1]^P obtained by cutting only along the hyperplanes sum_{i in T}w_i=1 for T in the support of nu. Indeed the target hinge expectation is affine on each cell and the source hinge expectation is convex. A maximum of a convex function on a compact polytope is achieved at some vertex (express each point as a convex combination of vertices). Therefore if the fixed laws violate (M), they have a violating price vector at such a vertex. On its fractional coordinate set F={i:0<w_i<1}, the incidence vectors of tight target faces sum_{i in T}w_i=1, restricted to F, span R^F. Otherwise a nonzero tangent direction supported on F preserves every active constraint and permits both small positive and negative perturbations, contradicting vertexhood. A tight face containing fractional coordinates has no unit-price coordinate, and contains at least two fractional labels. If all these tight faces contain exactly two fractional labels, the equations are w_i+w_j=1 on the edges of a graph. Full column rank forces every component to contain an odd cycle (a bipartite component has a nonzero alternating kernel vector), so every fractional price is 1/2. More general tight hypergraphs remain unrestricted; this is a necessary extremal reduction, not a proof of feasibility. In particular a generic claim that all witnesses can be rounded to binary is not justified by convexity alone.

**Clipping obstruction.** It is tempting to replace G_oplus(D) by max(0,G_oplus(D)) on each feasible D, and extend those values by Möbius inversion on K. This would preserve all feasible overload lower bounds and erase the low-load negative values. It is false that the new polynomial retains the upper bound. Take seven labels in increasing cost order,
\[
 x=(2,3,4,5,7,9,10)/20,\qquad
 w=(3,6,5,5,5,7,6)/8 .
\]
At T={2,3,4,6}, x(T)=21/20, W(T)=23/8. The original polynomial equals 77525/65536, while the feasible-value-clipped extension is 127701/65536. The true target hinge is 15/8=122880/65536, so clipping violates it by 4821/65536. These exact fractions are computed by the provided Wolfram code, using the explicit ordered sieve coefficients and Boolean inversion. This is not a counterexample to (M), only to this proposed repair.

**Systematic rounding obstruction.** Subset-dependent systematic rounding can preserve both hinge expectations exactly before enforcing the polynomial support. Given B, scan labels in increasing cost order and select a label whenever its price step crosses an integer from a uniform random starting phase t in [0,1). The total selected count N is floor(W+t) (almost surely); therefore E(N-k)_+=(W-k)_+ for every integer k. Applying the binary certificate to this rounded subset gives an exact functional sandwich. But the resulting function need not be supported on feasible monomials, because selection depends on other labels present. For the same seven-label example above, the Möbius coefficient of the averaged A on T={2,3,4,6} is 1/8, although T is infeasible. Reversing the rounding scan order gives the same nonzero coefficient in this example. The exact average is over the eight phases t=0,1/8,...,7/8 (piecewise constant on those intervals). Consequently the corresponding averaged binary hinge minorant has coefficient -1/8 on this forbidden monomial. Simple global masking and subset-dependent exact rounding thus face different obstacles; neither provides a proof by itself.

An initial finite test of the suffix formula in §2 counted all critical even suffixes, producing 11 disagreements in 3840 tested profiles. It was corrected to the first reached suffix, as the analytic proof requires. The corrected test has zero disagreements. The earlier formula is not used in any result here.

## 7. Arithmetic transfer with the signed low-load residual

Let Z(v)=sum_p min(z_p v_p(v),1) be a capped witness with active support Q of reciprocal mass <=K0, and let rho=n/M>=rho0>0. By the previous fixed-gap price-floor reduction, it suffices to study such capped witnesses for the remaining positive-density problem. This is a previous dependency, not a property asserted for every uncapped optimizer.

Use the same exact small profiles and cutoff as the prior signed reports: U=M^c, eta=sqrt(c), h the exact U-smooth part, retain h<=M^(eta/2), and use external labels Q0⊆(U,M^(1-eta)] with costs log p/((1-eta)log M). On each unsaturated profile s_h=Z(h)<1 define mu_h as counting ALL canonical rows with that exact core, externally squarefree and with full active external product <=M^(1-eta). Its support is feasible and all unpriced-cofactor multiplicities are retained. The canonical load equals s_h plus the external price W on these rows. On each h choose a single polynomial from: the bad-root certificate of the previous report, the signed linear variance polynomial (9), or the XOR polynomial (3), with core normalization. Define
\[
 \begin{split}
 \mathcal E_{\oplus,h}&=\sum_{B}\mu_h(B)\,[d_h E_\oplus(B;u)-C_{s_h}(B)],\\
 \mathcal E_{{\rm lin},h}&=\sum_{B}\mu_h(B)\,[d_h E_{\rm lin}(B;u)-C_{s_h}(B)],\\
 \mathcal E_{{\rm bad},h}&=\sum_B\mu_h(B) R_{\rm bad,h}(B),
 \end{split}
\]
where the root order may be optimized for that profile. Use the certificate with smallest aggregate bound on h. Coefficient base 3 works for all three. Every chosen polynomial is bounded above by the actual unsaturated target hinge since presence-only external load is dominated by Z. Only one polynomial is chosen on each exact h, so all target resources are disjoint between profiles, and none is used twice within a profile.

For clarity the signed comparison is as follows. Every monomial d<=M^(1-eta), so on exact profile h its quotient length is >=M^(eta/2). The standard fundamental lemma, as used in the previous signed report, gives a relative count error O(exp(-eta/(C_0c)))+o_c(1) on both J and I. The total weighted reciprocal norm on each h is <=exp(3K0); V_U sum_{h smooth}1/h=1. Thus the aggregate discrepancy of the selected polynomials is O_{K0}(exp(-eta/(C_0c)))M+o_c(M), uniformly over all positive shifts and profiles. Negative coefficients are transferred by the same absolute-error comparison.

The canonical active rank r_Q has E_J exp(t r_Q)<=exp((e^t-1)K0) by the nonnegative divisor expansion. Hence r_Q+4^r_Q is uniformly integrable. With fixed rank cutoff R0, the boundary rows whose active external product exceeds M^(1-eta) have count O_{K0,R0}(eta M)+o_c(M): fix all but the largest factor, use Mertens on an interval of logarithmic width eta log M with exponent at least (1-eta)/R0. External-square exceptions have count O(M/U). The exact smooth-core tail h>M^(eta/2) has count O(M exp(-eta/(2c))) by the smooth-part Rankin moment used previously. These discarded source and polynomial contributions are controlled by the same rank-tail argument; set the polynomial to zero outside moderate unsaturated profiles. Choose R0 first, then c small, then M large. This yields errors e_{K0}(c)M+o_c(M), with e_{K0}(c)→0. The saturated profiles use the previous disjoint linear payment from dense-signed-four-factor.md §4, not any of these unsaturated resources.

One further signed saving was lost in the earlier full-canonical-excess bound. Let
\[
 \mathcal S_A=\sum_{\substack{a\in A\\ a\text{ retained unsaturated}}}(2-Z(a))_+
   +\sum_{\substack{a\in J\setminus A\\a\text{ retained unsaturated}}}(Z(a)-2)_+ .
\]
Indeed on the retained unsaturated rows,
\(\sum_A(Z-2)=\sum_J(Z-2)_+-\mathcal S_A\) with both sums restricted to those rows. This is an exact identity. Applying the chosen signed polynomials to the full canonical measures gives
\[
 \boxed{\Phi_A(Z)\le 2n+
  \sum_{h:s_h<1}\min\{\mathcal E_{\oplus,h},
                      \mathcal E_{{\rm lin},h},
                      \mathcal E_{{\rm bad},h}\}
        -\mathcal S_A+e_{K0}(c)M+o_c(M).}               \tag{14}
\]
All multiplicities, signs on the complement, and actual target hinge are accounted for. The sum is only over moderate h. This is a joint compensation bound, not an addition of three independent lower bounds on the same penalty. In particular a sufficient new condition is that the sum of low-load XOR deficits be absorbed by its negative high-load reserves and S_A up to o(M). It is not known to hold for every fixed-gap witness. As a simpler bound the possible positive XOR residual is at most
\[
 \sum_{a\text{ retained unsaturated},\,Z(a)<2}
   \min\bigl\{\sum_{p>U,p\mid a}z_p(1-z_p),5/8\bigr\}.
\]
This term is on ALL such canonical rows, not just on A, and is not shown to vanish. The singleton example in §3 already illustrates why a naive pointwise argument cannot discard it. It is possible for S_A to vanish if A consists exactly of the overloaded canonical rows (ignoring exceptions); thus S_A alone does not close the problem.

The cap-normalization, price-floor and signed transfer are prior dependencies. At fixed positive density all errors o(M) are o(n); no interchange of c and M limits is asserted. If the remaining signed inequality in (14) or the full abstract (M) is established, the prior capped dual and LP rounding argument would close positive density with O(pi(M))=o(n) extra positions, and gluing to the previous vanishing-density results and Denis's sparse theorem would give universal coefficient two, conditional on their proof chains. Neither those chains nor the entire independent sparse theorem has been independently audited here. We have not proved the remaining signed inequality, so this is not a completion of stages 4 and 5.

## 8. Exact checks and status

Wolfram Language was used for all reported numerical checks. The corrected upper-sieve/XOR grid tested 60 deterministic sampled rational cost/price systems of six labels and all their 64 subsets: 3840 target checks, zero failures; zero failures of the corrected unique-suffix formula on feasible rows; all 303 overloaded feasible profiles paid. The raw first attempted formula gave 11 disagreements, diagnosed and corrected in §2. The exact clipping counterexample and forbidden systematic-rounding coefficient were separately recomputed. The integer-valued variance inequality was tested on 210 rational distributions supported on {0,1,2,3,4} with mass increments 1/6, zero failures; elementary constants and a negative-covariance pair example were also checked. These are finite supplemental checks, not the proofs. No enumeration of any g(n), and in particular no g(9),g(10) work.

| Claim | Status |
|---|---|
| Unique critical suffix (1) | PROVED |
| General XOR target minorant and exact overloaded-face payment (3)–(6) | PROVED |
| Signed low-load robust residual (7)–(10) | PROVED |
| Covariance correction and canonical no-gain (11)–(13) | PROVED (arithmetic part uses prior profile-sieve input) |
| Extremal price-vertex reduction | PROVED |
| Feasible-value clipping and systematic-rounding support proposals | REFUTED by exact examples |
| Joint signed arithmetic estimate (14) | PROVED as a deduction with stated prior transfer inputs |
| Elimination of the remaining low-load residual, full (M)/(R) | OPEN |
| Stages four and five; universal g(n)<=(2+o(1))n | OPEN |

No independent full-chain audit or Lean verification was performed. Prior files are preserved. Denis's repository was used only for reading. Code and recorded outputs are in ../../code/wolfram/verify_708_xor_compensation.wl, ../../code/wolfram/verify_708_xor_obstructions.wl and ../../results/xor_compensation_output.txt.
