# Moment projection, uniform links, and fractional-variance compensation

30 November 2026. Continuation of [feasible-monomial moment duality](erdos708-feasible-monomial-moment-duality.md), especially §§2,5,6.

**Status.** The general integrated moment inequality (M), and the full canonical robust bound (R), remain OPEN. We obtain an unrestricted-rank exact theorem for uniform cardinality complexes with completely arbitrary prices, a marginal-lifting theorem for a broader class of nonuniform threshold complexes, and two explicit robust residual bounds for general complexes. The variance residual transfers to the dense arithmetic problem. These are analytic results, not conclusions drawn from finite LP experiments. Stages four and five remain open.

## 1. Setup

Let P be a finite set with positive costs x_i<=1, prices w_i in [0,1], and core 0<=s<1. Let K={D⊆P:sum_D x_i<=1}, W(B)=sum_B w_i, U(B)=(s+W(B)-1)_+, L(B)=(s+W(B)-2)_+. A feasible polynomial is a function G(B)=sum_{D⊆B,D∈K}a_D, a_empty=0. The desired certificate has G<=U on all B and G>=L on feasible B.

We use the equivalence from [the previous report, §2](erdos708-feasible-monomial-moment-duality.md): existence of such a polynomial is equivalent to E_mu L<=E_nu U for arbitrary probability laws mu,nu with mu supported on K and equal feasible inclusion moments. The coefficient bound C=3 for any exact certificate is already proved there. We use its robust dual (R) for approximate certificates, without assuming the general conjecture. We do not try to prove the refuted general threshold comparison (T). The ordered binary-price certificate of §3–4 of the previous report is used as a black box in §5 below. Denis's [PRICE_AND_INVERSE](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/twelve_routes_2026_11_26/PRICE_AND_INVERSE.md) and [TWO_SPARES](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/uniform_three_2026_11_26/TWO_SPARES.md) were read for comparison. Their common-price arithmetic comparison is a different restriction from the arbitrary-price uniform-cost theorem proved here. No independent full-chain audit or literature-priority claim is made.

## 2. A signed moment projection lemma for arbitrary monotone slack pairs

For a downward-closed complex K, the values g(D) on feasible faces uniquely determine its feasible-monomial extension H(B) (allowing a constant coefficient in this section). Namely
\[
 a_D=\sum_{E\subseteq D}(-1)^{|D|-|E|}g(E),\qquad
 H(T)=\sum_{D\in K}u_T(D)g(D),\qquad
 u_T(D)=\sum_{\substack{D\subseteq E\subseteq T\\E\in K}}
              (-1)^{|E|-|D|}.
 \tag{1}
\]
Set u_T(D)=0 if D is not a feasible subset of T. If T is feasible, u_T is the point mass at T. This follows by Boolean Möbius inversion. The u_T are signed vectors, not generally probability measures.

For t∈T and D⊆T\{t}, splitting the sum in (1) according to membership of t proves
\[
 u_T(D)+u_T(D\cup\{t\})=u_{T\setminus\{t\}}(D).
 \tag{2}
\]
In particular,
\[
 H(T)-H(T\setminus\{t\})=
 \sum_{\substack{D\subseteq T\setminus\{t\}\\D\cup\{t\}\in K}}
 u_T(D\cup\{t\})[g(D\cup\{t\})-g(D)].
 \tag{3}
\]
We exploit (3) with a sign choice that simultaneously controls all target sets, not just the moment vector of a single infeasible T.

**Theorem 1 (uniform projection certificate).** Let K be the uniform complex of all subsets of size <=r, r>=0, on an arbitrary finite set P. Let l,u be real functions on all subsets with
\[
 0\le l(B)\le u(B),\quad u\text{ is inclusion-nondecreasing},\quad
 l(B\cup\{i\})\le u(B)\quad(i\notin B).
 \tag{4}
\]
Then there is a polynomial H on feasible monomials (possibly with a constant) such that
\[
 H(T)\le u(T)\quad\text{for every }T,\qquad
 l(D)\le H(D)\le u(D)\quad(D\in K).
 \tag{5}
\]
In fact choose
\[
 g(D)=\begin{cases}
 l(D),& |D|\equiv r\pmod 2,\\
 u(D),& |D|\not\equiv r\pmod 2.
 \end{cases}                                             \tag{6}
\]
If r>=|P|, the assertion is immediate from exact Boolean interpolation. Otherwise for |T|=k>r and D⊆T feasible,
\[
 u_T(D)=(-1)^{r-|D|}
                 \binom{k-|D|-1}{r-|D|}.
 \tag{7}
\]
This is the finite alternating binomial identity, obtained from Pascal's recurrence. Each term in (3) is nonpositive: when u_T(D+t)>0, (6) assigns l to D+t and u to D, and l(D+t)<=u(D) by (4); when the coefficient is negative, it assigns u to D+t and l to D, and l(D)<=u(D)<=u(D+t). Thus H(T)<=H(T-t) for every t∈T while T is infeasible. Delete arbitrary labels until a feasible r-set S remains. Then H(T)<=g(S)<=u(S)<=u(T). Feasible values satisfy (5) by construction. This also covers r=0 (constant g(empty)=l(empty)); no rank bound or sign condition on H at infeasible T is needed. □

Apply (4) with l=L,u=U above: removing one label decreases W by at most one, so L(B+i)<=U(B); U is monotone. Also g(empty)=0. Therefore the original integrated conjecture holds for arbitrary prices, core and rank whenever K is uniform. In particular, this is not just the earlier binary-price or fixed-small-rank result. Every certificate satisfies the already established C=3 bound. Note that H can be very negative on infeasible subsets; the upper inequality is all that is required there.

## 3. Exact extension by a free block and by marginal lifting

**Free-block extension.** Suppose K is the join of a full simplex on C and a uniform rank-r complex on P\C. This means precisely that all D⊆P with |D\C|<=r are feasible, with no restriction on D∩C. Theorem 1 still holds for this K and the general functions (4). For each A⊆C apply Theorem 1 to l_A(B)=l(A∪B) and u_A(B)=u(A∪B) on P\C. Conditions (4) are preserved. Form
\[
 H(T)=\sum_{A\subseteq C}
   \left(\prod_{i\in A}y_i(T)
         \prod_{i\in C\setminus A}(1-y_i(T))\right)
         H_A(T\setminus C).
 \tag{8}
\]
The selector equals one for the actual A=T∩C and zero otherwise. Expanding it gives only feasible monomials because C is free and every H_A has degree <=r on the other block. Thus (5) follows exactly. This extends the uniform theorem to genuinely nonuniform complexes. A free block can be empty; the link budget can be zero and have no compatible labels.

We now use local slack pairs but sum them against ONE actual target hinge, rather than adding independent lower bounds on that hinge. Fix any total order of P. For each q let P_{<q} be its predecessors, V_q(B)=sum_{i<q,i∈B}w_i. Define
\[
 m_{t,z}(v)=(v+z-t)_+-(v-t)_+,
 \qquad
 u_q(B)=m_{1-s,w_q}(V_q(B)),\quad
 l_q(B)=m_{2-s,w_q}(V_q(B)).
 \tag{9}
\]
These are functions on predecessor subsets. They are nonnegative, bounded by w_q, and nondecreasing in V_q. Also l_q<=u_q and l_q(B+i)<=u_q(B) because w_i<=1. Indeed m_{t,z}(v)=integral_0^z 1_{v+a>t} da, with endpoints immaterial. This is a relation between the two functions on nested sets, not an asserted comparison of arbitrary marginal threshold probabilities.

Write R_q=1-x_q and P_q={i<q:x_i<=R_q}. The predecessor link
\[
 K_q=\{D\subseteq P_q:\ x(D)\le R_q\}
\]
is precisely the sets of predecessors that can occur with q. Call q good for this order if K_q is a uniform complex, or the join of a full simplex and a uniform complex as in (8). More generally any predecessor link admitting (5) for the particular pair (9) can be called good. If l_q vanishes identically on K_q, take H_q=0 and also declare q good. We impose no condition on the sizes of the remaining bad links.

For each good q choose H_q from Theorem 1 or (8), applying (9) to P_q only. On an arbitrary predecessor subset B, evaluate it at B∩P_q. By monotonicity of u_q, the upper bound remains valid after ignoring incompatible predecessors. On a feasible row containing q, every predecessor is compatible, so the lower bound applies to its whole predecessor subset.

**Theorem 2 (marginal lift and residual).** The polynomial
\[
 G(B)=\sum_{q\in B,\ q\ {\rm good}} H_q(B\cap P_q)
 \tag{10}
\]
uses only feasible monomials with a_empty=0, satisfies G<=U everywhere, and on every feasible B satisfies
\[
 0\le G(B),\qquad G(B)\ge L(B)-R_{\rm bad}(B),\qquad
 R_{\rm bad}(B)=\sum_{q\in B,\ q\ {\rm bad}}
                    m_{2-s,w_q}(V_q(B)).
 \tag{11}
\]
The coefficients of (10) satisfy |a_D|<=3^|D|.

Proof. The factor y_q on each term makes every monomial feasible in the original complex, since its other labels are in K_q. For any B (even infeasible), summing the upper bounds u_q, including the unused nonnegative bad-root increments, telescopes:
\[
 \sum_{q\in B}m_{1-s,w_q}(V_q(B))
            =(s+W(B)-1)_+-(s-1)_+=U(B).
\]
Likewise the sum of all lower increments equals L(B). Each good term is nonnegative on a feasible B containing its root. This proves (11). Then 0<=G(D)<=U(D)<=|D| on every feasible D, so the Möbius bound of the preceding report applies unchanged to this partial certificate. □

If an order makes every root good, the full conjecture follows, at arbitrary rank and for arbitrary prices. A nonuniform example with unbounded population and unbounded rank is the following family: all small labels have the same cost a>0, and there may be arbitrarily many expensive labels, with costs >1/2 (not necessarily equal). Order the small labels first. The earlier link at a small root is uniform. At an expensive root all other expensive predecessors are incompatible, and its small-label link is uniform with the appropriate smaller rank. Thus (10) proves the full conjecture for this family. More generally, the free-block extension works whenever each relevant predecessor link has that structure. This is a sufficient order condition, not a characterization of all solvable complexes.

For arbitrary K the residual (11) is explicit and obeys
\[
 0\le R_{\rm bad}(B)\le
       \sum_{q\in B,\ q\ {\rm bad}}
          w_q\,1_{\{s+V_q(B)+w_q>2\}}.
 \tag{12}
\]
It can depend on the chosen order and can be minimized over orders. It only charges bad roots that actually contribute to the overloaded-source hinge. This is stronger than simply dropping all weights on those roots, but there is no universal proof that it vanishes. In particular the method does not assume a bound on the number of unpriced factors in an arithmetic row.

**Robust form.** For every finite nonnegative mu supported on K, every nu>=0, and m_lambda(D)=sum_{B⊇D}lambda(B), (10) gives
\[
 \sum_B\nu(B)U(B)
 +\sum_{\emptyset\ne D\in K}3^{|D|}
                |m_\mu(D)-m_\nu(D)|
 \ge \sum_B\mu(B)L(B)-\sum_B\mu(B)R_{\rm bad}(B).
 \tag{13}
\]
This follows by inserting G and bounding the difference of its two expectations coefficient by coefficient. Equivalently the optimum of (R) with C=3 is at least the rightmost source expression. The term on the right is measured on the full feasible canonical distribution if this is used in arithmetic, not just on A. No assumptions on normalization, target rank, or equality of moments are necessary in (13).

## 4. Limits of the marginal method and of sign choices

The all-good-order property does not hold for arbitrary threshold complexes. For example take five labels of costs (8,9,8,19,13)/47. Every possible last label has a predecessor link with no free cone vertex, and the five respective link face counts are 13,13,13,12,12, whereas a uniform link with the same maximum rank (three on four labels) would have 15. The exact maximal faces, in 1-based notation, are:
\[
\begin{array}{c|l}
 q& \text{maximal faces of link}\\ \hline
 1&45,\ 234,\ 235\\
 2&45,\ 134,\ 135\\
 3&45,\ 124,\ 125\\
 4&15,\ 25,\ 35,\ 123\\
 5&14,\ 24,\ 34,\ 123 .
\end{array}
\]
The intersection of each displayed facet family is empty, so none is a join with a nonempty free simplex. This is a structural obstruction to the sufficient order condition, not a failure of the desired integrated certificate. For general costs the signs in (1) depend on T and are not determined by cardinality parity as in (7). The proof of Theorem 1 therefore does not transfer by merely replacing rank with the maximum feasible rank.

Nor can one claim the general slack-pair theorem (5) for every threshold complex. The following exact example refutes that extension even for binary predecessor weights. It is relevant to the local marginal lift, not a new attempt to prove the already refuted general (T). Take costs (7,6,13,10,15,7)/26, all predecessor prices one, and l(B)=1_{|B|>=2}, u(B)=1_{|B|>=1}. These functions are exactly (9) for s=0 and a unit-price root. They satisfy (4). Encode masks in the usual least-significant-bit order. Put mass 1/12 at each mask in the following two lists:
\[
\begin{split}
 \mu:&\ 5,6,11,12,17,18,24,35,36,41,42,48,\\
 \nu:&\ 0,3,9,10,21,22,28,33,34,40,43,52.
\end{split}
\]
All mu masks are feasible. There are 27 feasible masks including the empty set; all 27 inclusion moments match exactly. But E_mu l=1, E_nu u=11/12. By the necessary direction of moment duality there is no such local slack-pair polynomial for this input. The same laws have E_mu(|B|-2)_+=4/12 and E_nu(|B|-1)_+=17/12, so they do NOT refute (M). To interpret this literally as a predecessor link in an original threshold complex, multiply all six costs by 1/2 and append a last root of cost 1/2; the feasible predecessor link of that root is unchanged. Thus one cannot finish the general proof by applying an unrestricted local theorem to every marginal and summing; integrated compensation between the marginals is essential.

Even on a uniform complex, the tempting alternative of using exact cap-one values on all lower-rank faces and adding the cap-two correction ONLY on maximal faces fails at growing rank. For the uniform rank-eight complex on nine labels of weights 1/5, define g(D)=min(W(D),1) on |D|<8 and min(W(D),2) on |D|=8. By (7), the feasible-monomial extension on the full nine-set, multiplied by 5, equals
\[
 \sum_{j=0}^8(-1)^{8-j}\binom9j
             \min(j,5+5\,1_{\{j=8\}})=-3.
\]
The required upper cap polynomial would have value >=1 there. This refutes this particular top-only upper-cap prescription, not the uniform theorem (which uses different values on all parity layers).

## 5. A second general robust bound: fractional variance

We give an independent integrated estimate, without any restriction on the cost complex beyond the threshold condition needed for the already proved binary-price certificate. First take core zero. For a fixed subset B, independently retain each i∈B with probability w_i, writing N for the retained count. Its expectation is W. Define
\[
 D_w(B)=\frac12\sum_{i\in B}w_i(1-w_i).
\]
The following elementary, sharp-in-general estimate is the key:
\[
 \boxed{
 \mathbb E(N-1)_+-(W-1)_+
 =\min(W,1)-1+\prod_{i\in B}(1-w_i)
 \le D_w(B).}
 \tag{14}
\]
For W<=1, the left side equals E(N-1)_+ <=E binom(N,2)=(W^2-sum_i w_i^2)/2 <=D_w(B). For W>=1 it is the product of (1-w_i). To prove product <=D_w(B), fix W and minimize
\[
 \sum_i w_i(1-w_i)-2\prod_i(1-w_i)
\]
over [0,1]^B with that sum. If two coordinates are fractional, vary them as w_i+t,w_j-t with all others fixed. The objective is a concave quadratic in t, whose quadratic coefficient is -2+2 product_{k≠i,j}(1-w_k)<=0. One of the two endpoints (where at least one of these coordinates reaches 0 or 1) has no larger objective. Repeatedly do this until at most one coordinate is fractional. Since W>=1 there is then a coordinate equal to one, so the product vanishes and the objective is nonnegative. This proves the inequality everywhere. Equality at w_1=w_2=1/2 shows the universal constant 1/2 in (14) cannot be decreased for this rounding-error estimate.

Let G_bin be the binary-price polynomial from the preceding report, §3–4, on the SAME threshold complex, with all selected labels priced at one. It satisfies G_bin(S)<=(|S|-1)_+ for all S and G_bin(S)>=(|S|-2)_+ for feasible S, with all coefficients of magnitude <=1 and zero constant. Take the expectation of G_bin over the retained S⊆B. Each coefficient is multiplied by product_{i∈D} w_i, so its support is unchanged. Because a subset of a feasible B is feasible, Jensen gives for feasible B
\[
 \mathbb E G_{\rm bin}(S)\ge \mathbb E(N-2)_+
                             \ge (W(B)-2)_+ .
\]
On every target B, the same expectation is <=(W(B)-1)_+ + D_w(B) by (14). Consequently
\[
 H(B)=\mathbb E G_{\rm bin}(S)-D_w(B)
 \tag{15}
\]
is an actual pointwise target minorant and on every feasible B
\[
 H(B)\ge(W(B)-2)_+-D_w(B).
\]
The coefficient magnitudes are <=1: all nonsingleton coefficients are bounded by the retention product; binary singleton coefficients are zero, and the new singleton coefficient is -w_i(1-w_i)/2. The polynomial may be negative on feasible rows, which is why the error must be summed over all canonical rows, not only the overloaded source rows.

For core s put d=1-s, v_i=min(w_i/d,1), b_i=(w_i-d)_+. Use the exact core normalization from the preceding report:
\[
 G_s(B)=\sum_{i\in B}b_i+d H(B;v).
\]
The upper hinge identity is U(B)=sum b_i+d(sum v_i-1)_+, and L(B)<=sum b_i+d(sum v_i-2)_+. Thus G_s<=U everywhere and
\[
 G_s(B)\ge L(B)-\frac{d}{2}\sum_{i\in B}v_i(1-v_i)
              \quad(B\in K).
 \tag{16}
\]
The coefficients are still <=1 in magnitude, because b_i>0 only when v_i=1 and the variance correction then vanishes at that singleton. Moreover d v_i(1-v_i)<=w_i(1-w_i): if w_i>d the left side is zero; otherwise it equals w_i(1-w_i/d). Therefore a simpler core-uniform error bound is D_w(B).

**Theorem 3 (variance-robust inequality).** For arbitrary mu supported on K and arbitrary nu>=0,
\[
 \boxed{
 \sum_B\mu(B)L(B)\le \sum_B\nu(B)U(B)
  +\sum_{\emptyset\ne D\in K}|m_\mu(D)-m_\nu(D)|
  +\frac12\sum_i w_i(1-w_i)m_\mu(\{i\}).}
 \tag{17}
\]
The last term can be replaced by the sharper normalized one in (16). Proof: insert G_s and sum the coefficient discrepancies as in (13), using magnitude <=1. In particular, when feasible moments match, the only error is the fractional variance of the source marginals. This is an unconditional bound for the abstract problem using the binary certificate, and supplies a valid lower bound on the robust optimum (R) even with C=1. The bound is exact enough to rule out a sequence of fixed-gap witnesses with negligible normalized fractional variance; it does not show that the variance is always negligible. We cannot add the lower bounds from Theorems 2 and 3: each already uses the whole same hinge. We may choose whichever certificate has the smaller residual.

## 6. Transfer of both new bounds to canonical arithmetic measures

We explicitly check the use of the earlier signed transfer, including the possible negative values of (15) on non-source rows. Let Q be the active prime support of a capped witness Z=sum_p min(z_p v_p,1) with sum_{p∈Q}1/p<=K0. For original fixed-gap witnesses at fixed positive density rho>=rho0, the existence of a new capped witness with such a bound follows from the earlier price-floor reduction in [slow density and fixed gap, §9](../03-transfer/erdos708-slow-density-and-fixed-gap.md). We use that reduction as an input, not as a claim about all original optimizers. The cap domination Phi_A(X)<=Phi_A(Z) is also an earlier input.

Let U_cut=M^c, eta=sqrt(c), Q0=Q∩(U_cut,M^(1-eta)], x_p=log p/((1-eta)log M), w_p=z_p. For each exact U_cut-smooth profile h<=M^(eta/2) of price s_h<1 apply one of (10) or (16). Set the resulting polynomial to zero on all other profiles. On any target, the presence-only external price plus s_h is no greater than the true capped price, so the polynomial is a minorant of the actual unsaturated hinge. Every monomial divisor d is <=M^(1-eta) and has distinct external bases. On the exact profile h the count of its multiples on either interval is the rough count of an interval of length M/(hd)>=M^(eta/2). Use precisely the standard two-sided fundamental-lemma estimate from [dense signed four factor, §4](erdos708-dense-signed-four-factor.md):
\[
 (1+O(e^{-\eta/(C_0c)})+o_c(1))\, M V_{U_cut}/(hd).
\]
The coefficients of (10) are <=3^|D| and those of (16) are <=1. Thus the total reciprocal norm is at most exp(3K0); also V_{U_cut} sum_{h smooth}1/h=1. The discrepancy between the sums of the signed polynomials on J=[1,M] and on the target I is O_{K0}(M e^{-eta/(C_0c)})+o_c(M), uniformly in the shift. This applies to negative monomials as well. No bound on the number of target labels is used.

For clarity, the exceptions on the canonical side are handled as in §7 of that earlier report, with the same order of limits. Active rank r_Q on J has exponential moments E_J e^{t r_Q}<=exp((e^t-1)K0) for every fixed t>0, by expansion and floor-count domination. Hence r_Q+(1+3)^{r_Q} has a uniformly integrable tail. Choose a fixed rank truncation R0 first. On rows of rank <=R0 the active external product >M^(1-eta) has frequency O_{K0,R0}(eta)+o_c(1), by fixing all but its largest prime and using the reciprocal prime mass of an interval with logarithmic width <=eta log M and lower exponent >=(1-eta)/R0. External squares on J occur on O(M/U_cut) rows. The exact smooth core >M^(eta/2) has count O(M exp(-eta/(2c))) by the earlier smooth-core moment bound; its source price tail is negligible as c→0 by the rank moment. At fixed R0, on the other exceptional rows the polynomial and source price are bounded by R0+4^{R0}+1. First choose R0 large, then c small, then M large. Thus there are errors e_{K0}(c)M+o_c(M) with e_{K0}(c)→0. Equivalently, one may use the previous report's two-parameter error notation and take the stated successive limits; an explicit rate in c is unnecessary. This argument accounts for negative polynomial values outside the retained feasible canonical measure. All multiplicities from unpriced cofactors are retained. No target positions are discarded.

Saturated original h-profiles are paid by the separate linear transfer of [the preceding signed report, §4, equation (7)](erdos708-dense-signed-four-factor.md), using only their own actual target hinge. This costs the same type of vanishing error. Thus there is no double expenditure between saturated and unsaturated profiles.

For (10), define E_bad(M,c) as the sum of (11)'s R_bad over ALL retained unsaturated feasible canonical rows, with s=s_h and the chosen (possibly profile-dependent) root order. For (16), sum D_w on these same rows, and bound it by the sum on ALL canonical multiples:
\[
 \sum_{v\in J} \frac12
     \sum_{\substack{p\in Q_0\\p\mid v}}z_p(1-z_p)
 \le \frac M2\sum_{p>M^c}\frac{z_p(1-z_p)}p .
\]
On retained canonical rows the external factors are squarefree, so (11)/(16) lower-bounds the full excess (Z-2)_+ except for the indicated residual. On rows outside A the excess is nonnegative, and the variance residual has already been included on all those rows. Therefore the same signed transfer gives the two alternative estimates
\[
 \boxed{
 \begin{aligned}
 \Phi_A(Z)&\le2n+E_{\rm bad}(M,c)+e_{K0}(c)M+o_c(M),\\
 \Phi_A(Z)&\le2n+\frac M2\sum_{p>M^c}\frac{z_p(1-z_p)}p
                         +e_{K0}(c)M+o_c(M).
 \end{aligned}}
 \tag{18}
\]
The constants are uniform in the permitted support, vector, source and all positive target shifts. Error divided by n is controlled at fixed rho0>0. These are separate bounds from separate certificates; take their minimum, not a sum of payments. The exact core cap and price-floor reductions remain dependencies for applying them to a hypothetical original LP counterexample.

**New arithmetic sufficient conditions.** Coefficient two follows for bounded-mass capped witnesses if the all-good-order property holds on the retained external complex for sufficiently small c (or if E_bad=o(M) in the successive limits); likewise if the macroscopic fractional variance in (18) tends to zero. A concrete first example, beyond common-price vectors, is a priced external band with exponents in [a,b] where for some fixed integer r,
\[
 rb<1,\qquad (r+1)a>1.
\]
With eta sufficiently small the external complex is uniform rank r (or full simplex if fewer than r labels), regardless of how different the individual fractional prices are. Arbitrary additional active primes below M^{o(1)} are in the small profile for fixed c. Exceptional active external labels of total weighted reciprocal mass o(1) may be removed: the source load loss is at most M sum z_p/(p-1)=o(M) and deleting prices only decreases the target hinge, so the bound for the reduced vector suffices. This is a sufficient class, not a reduction of all price vectors to one exponent band.

**Inverse bound.** If a fixed-gap capped witness satisfies Phi_A(Z)>=(2+epsilon)n and n>=rho0 M, then the variance estimate in (18) implies, for every sufficiently small fixed c and large M,
\[
 \sum_{p>M^c}\frac{z_p(1-z_p)}p\ge \epsilon\rho_0.
 \tag{19}
\]
Indeed absorb the two vanishing errors into epsilon n/2. The preceding five-factor localization remains a separate necessary condition. We do not infer that the intermediate-prime mass from that theorem and the fractional variance in (19) occur on the same primes. The price-floor reduction only implies a bounded reciprocal support mass, not vanishing variance. Thus (19) does not eliminate all fixed-gap witnesses. In particular the general robust inequality (R) for canonical measures has NOT been proved with an arbitrarily small residual.

## 7. Verification and remaining status

Exact Wolfram checks were performed on rational grids and structural examples. The first program tested 10,240 uniform-complex profiles for varying ranks, cores and prices, and 1,280 profiles for the nonuniform seven-label example of costs (2,2,2,2,2,11,13)/20 with arbitrary sampled fractional prices. It returned zero failures in both groups. The same run verified the five nonuniform link counts and the exact -3 top-only obstruction of §4. The second program verified (14) on 462 sorted rational price lists of length <=6, with zero failures, and all 27 moment equalities in the six-label local obstruction. Outputs are recorded exactly in the verification file. All affirmative theorems are justified by the analytic arguments above; the finite tests are not the proofs.

A separate exploratory SciPy/HiGHS LP used the equality of all feasible moments (including the empty moment), normalized the source overload to one, and minimized the target hinge over nonnegative source and target measures. For 6,7,8,11 abstract labels the deterministic random run tested respectively 204,226,234,25 inputs with positive feasible overload. The smallest numerical ratios were 1.3125, 1.3225806451612903, 1.2941176470588236, 1.2702702702706068. No numerical ratio below one was found. These are floating-point exploratory results; no exact optimum certificate is asserted, and they do not prove (M). This is not computation of any finite g(n). The LP program is supplied for reproducibility.

The remaining problem is the unrestricted interaction of fractional prices and nonuniform links: neither the bad-root residual nor the fractional-variance residual has been controlled by spare actual hinge or canonical moment structure in full generality. A one-step local comparison cannot simply be assumed for each marginal, as §4 shows. This run has not found a counterexample to the integrated (M), nor a proof for all threshold complexes.

If either the integrated conjecture or the needed averaged robust inequality is eventually proved, [the previous moment report, §6–7](erdos708-feasible-monomial-moment-duality.md) gives the conditional arithmetic completion, with uniform coefficient control and the rank-cutoff/c/M order of choices. At positive density ordinary-product LP rounding costs pi(M)=o(n), with valuation slacks repaired using interval capacity. The vanishing-density synthesis of the earlier project relies in part on the independent sparse theorem; its full proof chain was not audited here. It is not asserted as a new unconditional result of this report. Since the remaining positive-density theorem has not been established, stages 4 and 5 and unrestricted g(n)<=(2+o(1))n remain OPEN.

| Result | Status |
|---|---|
| Uniform moment projection theorem, arbitrary fractional prices and rank | PROVED |
| Free-block extension and all-good-link order theorem | PROVED |
| Robust bad-root residual (13) | PROVED |
| Fractional variance rounding error (14) and robust comparison (17) | PROVED |
| Arithmetic residual bounds (18), with indicated previous transfer inputs | PROVED as a deduction |
| Nonuniform all-good-order assumption and general local slack-pair extension | REFUTED by explicit examples |
| General integrated (M) or full canonical robust bound (R) | OPEN |
| Universal coefficient two, stages 4 and 5 | OPEN |

Code: ../../code/wolfram/verify_708_uniform_link_lift.wl, ../../code/wolfram/verify_708_fractional_variance.wl and ../../code/python/explore_708_moment_ratio.py. Results: ../../results/moment_projection_variance_output.txt. Prior files preserved. No writes to Denis's repository, no g(9),g(10) computations, no Lean verification and no full independent audit.
