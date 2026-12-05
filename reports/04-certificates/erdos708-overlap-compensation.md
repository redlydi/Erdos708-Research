# Anchored certificates and quadratic overlap compensation

30 November 2026. **Stage 4 remains OPEN.** Continuation of [global high-moment cone](erdos708-global-high-moment-cone.md), at d85f0d9695918bd82b78bf1f90055e3364ccc27e. This report proves exact gluing with high-load feasible interfaces, a direct quantitative canonical robust bound for arbitrary fractionally overlapping families of certified blocks, and a deletion/link sign lemma. It also gives exact obstructions to two natural one-spare approaches. The general finite (M) and the uniform canonical (R) with vanishing error are NOT proved. No independent repository or its certificates were inspected; no stage-5 or finite g(9),g(10) work.

## 1. Setup

Let P be a finite label set, 0<x_i<=1, 0<=w_i<=1, K={B:x(B)<=1}, and 0<=s<1. Write W(B)=sum_B w_i, U_s(B)=(s+W(B)-1)_+, L_s(B)=(s+W(B)-2)_+. An exact certificate means a polynomial supported on K, with zero constant, G<=U_s on every mask and G>=L_s on K. The norm bound |a_D|<=3^|D| for an exact certificate follows from feasible-value inversion as in [moment duality](erdos708-feasible-monomial-moment-duality.md). We use the earlier ordered lower union sieve and arithmetic transfer as stated inputs; they are not independently re-audited here.

We will use supermodularity of U_s: U_s(S)+U_s(T)<=U_s(S union T)+U_s(S intersect T). Indeed the increase of (v+s-1)_+ from adding a nonnegative amount is nondecreasing in v. This also proves monotonicity of the marginal upon increasing its base set.

## 2. Anchored interpolation

**Theorem 1.** Suppose K is uniform of rank r, or a join of a free simplex and a uniform complex. For every feasible anchor C there is an exact certificate satisfying the additional inequalities

G(B)>=U_s(B intersect C) for every feasible B,
G(B)=U_s(B) for every B subset C.                                      (1)

No bound on W(C) or r is imposed.

Proof for uniform K. Define u(B)=U_s(B) and l(B)=max(L_s(B),U_s(B intersect C)). Then 0<=l<=u, u is monotone, and for t outside C and outside B,

l(B+t)<=u(B).                                                         (2)

The hinge L_s(B+t) is at most U_s(B) since w_t<=1; the other term does not change. On feasible D prescribe g(D)=l(D) if r-|D| is even, and u(D) otherwise. Extend by feasible Boolean inversion. Write the extension at T as sum_D b_T(D)g(D). In the uniform complex for |T|>r, b_T(D)=(-1)^(r-|D|) binom(|T|-|D|-1,r-|D|) on D subset T, |D|<=r, and zero otherwise. The deletion identity is

G(T)-G(T-t)=sum_{D subset T-t, |D|<=r-1} b_T(D+t)[g(D+t)-g(D)].

For t outside C all summands are nonpositive: if the coefficient is positive, the two values are l(D+t) and u(D), and (2) applies; otherwise they are u(D+t) and l(D), and monotonicity applies. Because |C|<=r, every infeasible T has some t outside C. Repeated deletion yields a feasible S, with G(T)<=G(S)<=u(S)<=u(T). On feasible faces the inequalities hold by prescription, and on C we have l=u. If r is at least the number of labels the assertion follows directly by full Boolean interpolation. The empty value is zero.

For a join with a free simplex F, condition on each exact subset A of F. On the other block use the uniform proof with u_A(B)=U_s(A union B), l_A(B)=max(L_s(A union B),U_s((A union B) intersect C)), and anchor C minus F. The proof does not require the constant of each slice to be zero. Multiply each slice by its exact F-mask indicator and sum. All resulting monomials are feasible in the join, and the full constant is zero. This proves (1). The coefficient norm follows from 0<=G(D)<=U_s(D)<=|D| on K. QED.

The key difference from the earlier all-good-link theorem is that a uniform certificate can be prescribed to equal the **upper** hinge on a feasible common interface, not merely to sandwich the two hinges. The anchor need not be a free face in the uniform block.

## 3. Exact global gluing with arbitrarily high interface load

**Theorem 2 (common interface, arbitrary incidence).** Let P_j cover P and let C consist of all labels belonging to at least two blocks. Suppose C is feasible and each block admits the anchored certificate (1) with anchor C_j=P_j intersect C. In particular Theorem 1 supplies such certificates for uniform and free-simplex/uniform blocks. Define

G(B)=U_s(B intersect C)+sum_j [G_j(B intersect P_j)-U_s(B intersect C_j)].       (3)

All exact U terms here are supported on feasible subsets of the indicated anchors. Formula (3) is a target minorant on every B, is nonnegative on feasible B, and satisfies there

G(B)>=U_s(B intersect C)+sum_j [L_s(B intersect P_j)-U_s(B intersect C_j)]_+ .  (4)

If each overloaded feasible B is contained in some block, (3) is an exact certificate, with coefficient base 3 independent of the number of blocks and the interface load.

Proof. The private sets P_j minus C are disjoint. By the local upper bound and monotonicity of marginals of U_s, each bracket in (3) is at most the increase in U_s upon adjoining B intersect (P_j minus C) to the entire B intersect C. The sum of such increases is at most the increase obtained by adjoining all the private sets (use supermodularity successively). This proves the target inequality. For a feasible B each bracket is nonnegative by (1), and is at least the difference L_s-U_s(C_j), proving (4). If B is contained in block j, then B intersect C=B intersect C_j, and its bracket together with the common term is G_j(B)>=L_s(B); all other brackets are nonnegative. Nonnegativity on every feasible B gives the usual coefficient norm, even without the containment condition. QED.

**Theorem 3 (junction-tree interface).** Suppose the blocks are vertices of a tree and the blocks containing any given label form a connected subtree. Let S_e be the intersection of the two blocks at edge e. In each block P_j suppose the union C_j of its incident S_e is feasible and its induced complex admits (1) for C_j. Then

G(B)=sum_j G_j(B intersect P_j)-sum_e U_s(B intersect S_e)                  (5)

is a target minorant, nonnegative on K. For any choice of root r and feasible B it satisfies

G(B)>=L_s(B intersect P_r)+
       sum_{j != r}[L_s(B intersect P_j)-U_s(B intersect S_{j,parent})]_+.    (6)

If every overloaded feasible B lies in some block, it is exact.

Proof. In a parent-first ordering, intersection of a new block with the previous union is precisely its parent separator, by the connected-subtree property. Apply supermodularity successively to obtain the target bound. Rooting the same expression (5) at any block, each nonroot term is G_j-U_s(S_parent), which is at least zero and at least L_s-U_s(S_parent) by (1). This proves (6); choose a block containing B as root for the exact lower bound. Again the norm is automatic. QED.

These results remove the earlier requirement W(overlap)<=1-s for the stated feasible-interface structures. They do not require overlaps to have small load. For example take common labels of costs 1/5,1/5,1/5 and two private labels of costs 11/20,11/20. Blocks are the common triple plus one private label each, both uniform rank three. The two private labels are incompatible; all feasible masks are covered. Give prices (4/5,3/4,2/3,1,3/4). The shared load is 133/60>2 and the old low-load overlap hypothesis fails. The new exact certificate works (verified on all 32 masks). This illustrates the extension of the earlier gluing criterion, not a claim that this example was inaccessible to every other prior method.

## 4. Arbitrary overlap: a quadratic majorant for the compensation tax

The next result drops the feasible-interface and tree hypotheses. Work first at s=0 with prices u_i in [0,1] and write U=(sum u_i-1)_+, L=(sum u_i-2)_+.

For any block C, let B_C be the ordered lower Boolean union sieve at budget 1 on C, with increasing cost order. As in the previous moment report, it has coefficients in {-1,0,1}, all feasible; it is <=1_{nonempty} on all masks and takes values 0 or 1 on feasible masks. It is obtained by expanding the exact descending union nodes, discarding a positive (odd) node D whenever x(D)+min_{i in D}x_i>1. A discarded positive node is a nonnegative exact-node function.

Let T be an independent Bernoulli mask with inclusion probabilities u_i. Put

H_C(B)=sum_{i in C intersect B}u_i-E[B_C(T intersect B intersect C)].        (7)

This is a feasible polynomial with zero constant and coefficients of magnitude at most one (including the singleton coefficients, which are either 0 or u_i).

**Lemma 4.** On every mask H_C(B)>=U(B intersect C). On each feasible mask B,

0<=H_C(B)<=sum_{i in B intersect C: x_i>1/2}u_i+
             2 sum_{i<j in B intersect C}u_i u_j.                           (8)

Proof. The sieve is a union lower bound, and the probability of nonempty independent thinning is <=min(1,sum u_i). This proves the upper-hinge majorization on all masks. On a feasible B it remains to bound the deficit of the lower union. For any feasible submask S of B intersect C, a discarded node D contributes at S only when it is S itself: a proper D with nonzero exact-node value would omit a present label of cost at least min x(D), contradicting the stopping inequality and feasibility. Thus the sieve deficit on S is either 0 or 1, and is 1 only when S is a discarded odd node, with no shorter descending odd suffix already discarded.

Across all submasks of a fixed feasible B intersect C there is at most one such critical S. Indeed, any label of (B intersect C) minus S must have cost strictly less than min x(S), or the feasibility inequality is contradicted. Hence S is a cost-ordered suffix, and it must be the first odd suffix passing the discard test. Ties cause no ambiguity since the inequality is strict. If its cardinality is one, its cost exceeds 1/2 and the probability of this exact thinned mask is at most the corresponding u_i. If its cardinality is at least three, its probability is at most u_i u_j for two distinct labels in it. The entire expected sieve deficit is therefore bounded by the first sum in (8) plus the pair sum with coefficient one. Finally, the difference between sum u_i and the union probability is at most the same pair sum, by the two-term Bonferroni inequality. Combine these two bounds to obtain (8). QED.

In particular on cheap singleton overlaps H_C is exactly zero at core zero. Large overlap load or a large number of labels does not itself imply a large canonical tax.

## 5. Fractional gluing for arbitrary interacting families

**Theorem 5.** Let P_j be an arbitrary finite ordered family of blocks, each admitting an exact certificate G_j at the normalized prices u_i. Assign fractional participation weights 0<=alpha_j<=1. Let Delta=max(1,max_i sum_{j:i in P_j}alpha_j). For t in (0,1] let the active blocks be those with alpha_j>=t, and put

C_{j,t}=P_j intersect (union of earlier active blocks)

for each active j (empty for the first). Define the single polynomial

G(B)=integral_0^1 [sum_{active j}G_j(B intersect P_j)-
                           sum_{active j}H_{C_{j,t}}(B)] dt.               (9)

The integral is a finite sum of constant layers. For all masks G<=U. On every feasible B,

G(B)>=sum_j alpha_j L(B intersect P_j)-T(B),                               (10)
T(B)=integral_0^1 sum_{active j}H_{C_{j,t}}(B)dt.

The coefficient base can be taken as 6 Delta, without a bound on the number of blocks or their unweighted multiplicity.

Proof. At each layer apply the supermodular union inequality successively. Sum of the local hinges minus the exact hinges on the incremental intersections is <=U on the union of active blocks, hence <=U(B). Replacing the exact intersections by majorants (7) only decreases the expression. Integrate over an interval of length one. This is a single target minorant; no additional independent lower bound on the same target penalty is added. Local lower inequalities give (10). For each nonempty monomial D, choose any i in D. At a given layer the number of contributions from local certificates and from overlap taxes is bounded by the number of active blocks containing i, each bounded separately. The integral of that number is <=Delta. Thus |a_D|<=Delta(3^|D|+1)<=(6 Delta)^|D|. QED.

Define E(B)=[L(B)-sum_j alpha_j L(B intersect P_j)]_+. The residual in (10) is bounded by E(B)+T(B). If each overloaded B has fractional covering weight sum_{j:B subset P_j}alpha_j>=1, then E(B)=0; the tax remains. The exact-interface theorems instead have no tax residual. No fractional covering or reciprocal-mass condition is assumed for Theorem 5 itself.

For a nonzero core s, set d=1-s, u_i=min(w_i/d,1), b_i=(w_i-d)_+. The exact earlier identities give U_s=sum b_i+d U and L_s<=sum b_i+d L. Lift (9) by sum b_i+d G, adding the singleton terms only ONCE. It is a target minorant with source deficit at most d(E+T), and coefficient base C0=7 Delta suffices. Thus (8) is applied to normalized prices and no spurious singleton tax from w_i>d is needed.

## 6. Direct canonical robust inequality

Let mu be any nonnegative measure supported on K, and nu arbitrary nonnegative. With the lifted polynomial above, insert its two expectations in the moment discrepancy and use (10). This gives a direct lower bound for the original (not high-only) boxed robust optimum:

V_{C0}(mu) >= mu L_s - d mu E - d mu T.                                    (11)

Equivalently the right side is bounded above by nu U_s + sum_{nonempty D in K} C0^|D| |m_mu(D)-m_nu(D)| for every nu. This is an explicit analytical lower bound, not an equivalence or an assumption of the desired inequality. The tax polynomial may be negative after subtraction on low feasible faces; therefore (11) is not asserted for the restricted high-only optimum.

Assume the canonical arithmetic setup of the prior signed transfer: fixed positive density rho>=rho0, active reciprocal mass <=K0, cutoff Ucut=M^c, eta=sqrt(c), exact smooth cores h<=M^(eta/2), unsaturated s_h<1, external squarefree active labels p in (Ucut,M^(1-eta)], cost log p/((1-eta)log M). Let mu_h count the retained canonical rows with exact core h, external squarefreeness and active external product <=M^(1-eta). For a feasible singleton or pair the earlier two-sided sieve estimate for the full exact-core bank gives

m_mu_h(D) <= (1+e(c)+o_c(1)) M V_U /(h prod_{p in D}p),                    (12)

where V_U=prod_{p<=Ucut}(1-1/p), e(c)->0, uniformly. The restriction to retained rows only decreases the count. Infeasible pair moments of mu_h are zero. For each h the blocks, weights, overlap sets and normalized prices may be chosen separately, with the same bound Delta fixed independently of M,c. Write lambda(C)=sum_{p in C}1/p and lambda_exp(C)=sum_{p in C:x_p>1/2}1/p. From (8),(12) obtain

mu_h T <= (1+e(c)+o_c(1)) M V_U/h *
          integral_0^1 sum_{active j} [lambda_exp(C_{j,t})+
                                         lambda(C_{j,t})^2] dt.            (13)

Indeed the weighted pair sum with factor 2 is at most the square of the reciprocal mass since u_i<=1. The proof uses the actual canonical multiplicities, not a hypothetical independent target model.

Let E_total=sum_h d_h mu_h E and
O_total=V_U sum_h (d_h/h) integral_0^1 sum_active
          [lambda_exp(C_{j,t})+lambda(C_{j,t})^2] dt.
Here the sums range only over retained unsaturated cores. Then the earlier signed arithmetic transfer of bounded-coefficient feasible polynomials gives

Phi_A(Z) <= 2n - S_A + E_total
            +(1+e(c)+o_c(1)) M O_total + e_{K0,Delta}(c)M+o_c(M).          (14)

The source-selection slack is exactly
S_A=sum_{a in A}(2-Z(a))_+ +sum_{a in [1,M] minus A}(Z(a)-2)_+ >=0.
It is subtracted once since sum_A Z -2n = sum_[1,M](Z-2)_+-S_A.

Transfer details: use (9) lifted on each retained unsaturated profile, with coefficient base 7 Delta. The reciprocal coefficient norm is bounded by exp(7 Delta K0), so the signed exact-core bank comparison is uniform. On canonical rows excluded from mu_h use the absolute bound (1+7 Delta)^r on polynomial values and r+1 on capped load. The uniform exponential moments of active rank, the fixed-rank boundary count followed by the tail limit, the smooth-core Rankin estimate and the external-square exception are the same inputs as in the earlier transfer. Choose a rank tail cutoff first, then c small, then M large; there is no restriction to fixed rank in (9) or (11). Saturated profiles use their own disjoint linear payment as in dense-signed-four-factor.md §4. Hence there is no double use of the target hinge. Formula (14) is a deduction from those stated prior analytic estimates, not an independent proof of the full previous chain.

A useful genuine vanishing-error criterion follows from

integral_0^1 sum_active lambda(C_{j,t}) dt
 = sum_p [sum_{j:p in P_j}alpha_j - max_{j:p in P_j}alpha_j]/p <= Delta K0.   (15)

Each occurrence beyond the first in a layer contributes exactly once; a label absent from all blocks contributes zero. If all layer intersections are cheap and max_{j,t}lambda(C_{j,t})<=delta, then O_total<=delta Delta K0, using V_U sum_{h smooth}1/h=1. In particular for bounded Delta, if the weighted source coverage deficit is o(M) and delta tends to zero (in the successive-limit sense), (14) yields Phi_A(Z)<=2n+o(n) at positive density. It is enough also to allow expensive intersections of total averaged reciprocal mass o(1). The overlap loads themselves need not tend to zero; total number of labels may grow without bound.

This proves a new sufficient arithmetic class and a quantitative canonical estimate. It does NOT prove that suitable families exist for all fixed-gap witnesses. In particular a bound on total reciprocal mass alone does not ensure the quadratic sum tends to zero. A fixed-gap witness would force E_total+M O_total to remain macroscopically positive for every such family with bounded Delta and negligible transfer error.

## 7. Obstruction to simply using very many tiny blocks

Under (12), let all local blocks have reciprocal mass <=alpha, and suppose their fractional multiplicity is <=Delta. Since (sum_{i in B intersect P_j}u_i-2)_+ <= binom(|B intersect P_j|,3) for all ranks, the same sieve moment estimate for feasible triples gives

sum_j alpha_j mu_h L(B intersect P_j)
 <= (1+e(c)+o_c(1)) M V_U/(6h) * alpha^2 Delta K0.                         (16)

This follows by bounding the distinct reciprocal triple sum by lambda(P_j)^3/6 and summing sum_j alpha_j lambda(P_j)<=Delta K0. Infeasible triples have zero source moment. The notation alpha_j denotes participation and alpha the mass cap, distinct quantities.

Thus if a canonical normalized excess has positive limiting mass, it cannot be paid by arbitrarily small local blocks with bounded fractional multiplicity, even before paying the overlap tax. This is an analytical limitation on the gluing scheme, not a counterexample to (M) or (R). It explains why (15) cannot be turned into a general proof merely by making all blocks tiny.

## 8. Cheapest-label deletion and a useful facet sign condition

Let i be a minimum-cost label. On the other labels write K0 for the deletion (budget 1) and K1 for the link (budget 1-x_i, with individually incompatible labels omitted). Every face of K0 minus K1 is maximal in K0: adjoining any new label costs at least x_i.

**Lemma 6.** Suppose G0 is an exact certificate for the deletion at core s, and its coefficients on K0 minus K1 are nonpositive. Suppose the link admits a certificate G1 for the conditional core s+w_i (allow a constant for this conditional polynomial). Then the full complex admits an exact certificate.

If s+w_i>=1, the link certificate can simply be the linear upper hinge using compatible labels only; it is exact as a sandwich on feasible link masks and is a minorant when other labels are present. For s+w_i<1 the usual definition applies. For an empty link take the corresponding constant.

Proof. Let G0^1 retain just the link monomials of G0. Define

G(B)=G0(B minus i)+1_{i in B}[G1(B minus i)-G0^1(B minus i)].

All monomials are feasible; G has zero constant. On masks without i the certificate is G0. On masks with i, the expression is G1 plus the sum of the boundary monomials of G0. This sum is nonpositive on all masks by hypothesis, giving the target bound. It vanishes on feasible masks with i because none of those boundary monomials can be present. The source lower bound is then exactly the link lower bound. QED.

In a uniform complex the unanchored parity certificate has nonpositive coefficients on every maximal face, at any core s<1. To see this, fix a maximal D of size r>=1 and pair each subset E not containing a chosen i in D with E+i in the Boolean inversion for a_D. One is a positive term assigned L_s, the other a negative term assigned U_s. Either L_s(E+i)<=U_s(E) by the unit price bound, or L_s(E)<=U_s(E+i) by monotonicity. Thus every pair contributes <=0.

The deletion lemma consequently solves insertion into a uniform deletion when the link itself is certified (for example it is uniform or a free-simplex/uniform join). This is an exact arbitrary-rank construction. It does not establish a general induction: at a new maximal face containing i the coefficient is the difference a^1_D-a^0_D, and nonpositivity of the two coefficients separately does not imply nonpositivity of their difference. We did not prove the coupled sign requirement for general threshold complexes. For the unanchored uniform sign result see the exact checks below.

## 9. Two failed routes to a general proof

### 9.1 Exact interior marginal payment with one spare

One tempting approach is to scan labels by increasing cost, pay each marginal of the target hinge exactly whenever a later label exists, and leave the last price unpaid (at most one). It would suffice to find, in any predecessor link, a lower polynomial for the marginal function that equals it whenever there is one maximum-cost spare and is nonnegative on all feasible predecessor masks. This local assertion is false.

Take six equal-cost predecessor labels with uniform rank four and f(B)=(1/2)1_{|B|>=2}. It is the actual marginal m_{1,1/2}(V) with predecessor prices 1/2. For a literal link take all costs including the root equal to 1/5, and put the root after the six predecessors in the tie order. The link budget is 4/5. Masks of rank at most three have one root-sized spare.

Suppose a lower polynomial on feasible monomials agrees with f at ranks <=3 and is nonnegative on rank four. At the six-mask, uniform moment inversion gives the contribution of rank two as 15*3/2 and of rank three as -20*2/2; ranks zero and one contribute zero. Each rank-four feasible value has coefficient +1. Consequently G(full)>=5/2, but f(full)=1/2. This contradicts the required target minorant. Thus even a one-spare exactness property cannot justify the proposed marginal proof. This does not refute integrated (M), including for this uniform original cost complex.

### 9.2 Deleting the largest cost label in the source prescription

On feasible D one can prescribe g(D)=U_0(D minus its largest-cost label), which lies between L_0(D) and U_0(D). Its unique feasible-monomial extension need not be a target minorant. Take costs (2,2,9,9,13,14,15,17)/28 in this order and prices (1,6,10,8,8,8,8,6)/10. Boolean inversion followed by dropping infeasible monomials gives G(full)=27/5, whereas U_0(full)=9/2, a violation of 9/10. The exact rational check is included. This refutes the prescribed feasible values, not the existence of other feasible certificates.

We also considered choosing parity from the maximum completion rank of each face and small exploratory floating-point feasibility screens; neither supplied a general proof. Numerical absence of a counterexample was not used as a theorem.

## 10. Verification and status

Exact rational Wolfram checks (three independent evaluations) verify:
- ordered overlap-tax upper and feasible lower estimates on three six-label systems, 192 target masks and 133 feasible masks, zero failures;
- anchored uniform interpolation on three systems, 256 target masks and 163 feasible masks, zero failures, and exact anchor values;
- exact two-block high-overlap gluing, 32 targets and 22 feasible masks, zero failures;
- uniform maximal-coefficient signs on rank 1 through 5 at cores 0,1/3,2/3, zero failures;
- both exact obstructions in §9, with violations 2 and 9/10;
- arbitrary fractional overlap and common-interface inequalities on two additional systems, 192 targets and 149 feasible masks, zero failures.

The first evaluation emitted a symbolic undefined-global-name warning for local function names; the actual exact output and warning are recorded. The other evaluations returned their exact outputs without warnings. The proofs do not rely on grid testing. No universal finite enumeration or independent full-chain verification was attempted.

| Claim | Status |
|---|---|
| Anchored uniform and free-block interpolation | PROVED |
| Exact common-interface and junction-tree gluing, arbitrary interface load | PROVED under stated structural hypotheses |
| Fractional gluing for arbitrary incidence, quadratic overlap tax | PROVED |
| Explicit canonical robust lower bound (11)-(14), vanishing-overlap class | PROVED as deduction with stated previous arithmetic inputs |
| Tiny-block obstruction, all ranks | PROVED |
| Cheapest-label sign lemma and uniform maximal signs | PROVED |
| Exact one-spare marginal extension and fixed largest-label deletion prescription | REFUTED |
| Suitable families for every fixed-gap canonical witness | OPEN |
| General (M), universal canonical (R) with vanishing error, stage 4 | OPEN |

No claim of literature priority. No changes to previous reports. All arithmetic conclusions here concern the capped dual, not stage 5. The remaining substantive requirement is a vanishing-error global construction or a different universal bound: neither the fractional gluing theorem nor the sign lemma implies it. Code: ../../code/wolfram/verify_708_overlap_compensation.wl; exact outputs: ../../results/overlap_compensation_output.txt.
