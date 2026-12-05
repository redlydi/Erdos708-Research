# Global high-moment elimination and the reduced penalty cone

30 November 2026. **Stage 4 remains OPEN.** This report proves an exact global elimination of all low-load feasible moments, a robust optimization identity for simultaneous elimination of negative low-load values, an exact structural gluing theorem, and several obstructions to stronger shortcuts. It does NOT prove the unrestricted integrated inequality (M), nor the requisite canonical robust inequality with vanishing error. Stage 5 and finite g(9),g(10) are outside scope. Only the main repository was consulted. The prior transfer estimates are used as inputs, not independently re-audited.

## 1. Setup

Use the notation of [moment duality](erdos708-feasible-monomial-moment-duality.md) and [interaction repair](erdos708-interaction-repair-and-canonical-obstruction.md). Let P be finite, x_i in (0,1], w_i in [0,1], s in [0,1), and K the downward-closed complex x(D)<=1. Put d=1-s, W(B)=sum_{i in B} w_i, U(B)=(W(B)-d)_+, L(B)=(W(B)-1-d)_+. The desired exact certificate is a feasible-monomial polynomial G with zero constant, G<=U on every target mask and G>=L on K. The integrated inequality (M) compares mu L to nu U when mu is supported on K and all nonempty feasible inclusion moments match. All measures below are nonnegative finite unless explicitly described as signed.

Define the high feasible family H={D in K: W(D)>d} and the low family Q={nonempty D in K: W(D)<=d}. H is upward closed within K, Q downward closed among nonempty faces. In particular every high feasible superset of a high face remains high.

## 2. Exact elimination of low moments

**Theorem 1 (high-only equivalence).** The following are equivalent for fixed x,w,s:
(a) the original finite (M);
(b) mu L<=nu U for every mu supported on K and arbitrary nu with m_mu(D)=m_nu(D) only for D in H;
(c) existence of a target minorant G supported exclusively on H, with G>=L on K.

Proof. To deduce (b) from (a), take any pair matching high moments. In decreasing cardinality, process every D in Q. If its moment is smaller on one side, add mass equal to the difference at the mask D on that side. This changes neither objective (both U(D) and L(D) are zero), no high moment (a high face cannot be contained in D), and no previously processed distinct moment of at least the same size. At termination all nonempty feasible moments match. Equalize total masses by adding empty masks, then normalize if necessary. Apply (a). The reverse is immediate.

An exact certificate automatically vanishes on every low feasible mask, since 0=L<=G<=U=0 there. By Boolean inversion and downward closure, every low coefficient vanishes as well. Conversely finite LP/Farkas duality using only the variables a_D for D in H gives (c) from (b): the dual of infeasibility is precisely a strict counterexample to (b), as in the original moment report. The coefficient norm remains automatic, |a_D|<=|D|2^(|D|-1)<=3^|D|, since 0<=G(E)<=U(E)<=|E| on all feasible E. QED.

Consequences: no exact certificate needs negative values on low-load faces or even any low-load monomial. One can discard low-load masks from both measures in the high-only formulation. In a minimizing target law one can also discard any target mask containing no high feasible face: it contributes no constrained moment and has nonnegative cost. These are simultaneous, global statements; they do not follow from clipping the values of an already chosen polynomial. They do not prove that the remaining high-only LP is feasible.

## 3. Exact robust identity for global low-face augmentation

Fix C>=1. Let V_C(mu) be the original boxed optimization (R), and V_C^H(mu) the same optimization with coefficients restricted to H. Thus the latter has the exact dual

V_C^H(mu)=inf_{nu>=0} [nu U + sum_{D in H} C^|D| |m_mu(D)-m_nu(D)|].       (1)

This follows by finite LP duality, eliminating the upper/lower coefficient-bound multipliers. There is no mass constraint on nu.

**Theorem 2.** Let Lambda be the cone of measures supported on low feasible masks (empty allowed). Then

V_C^H(mu)=inf_{lambda in Lambda} V_C(mu+lambda).                           (2)

Proof by duality: for any lambda in Lambda and any nu, the full discrepancy objective for mu+lambda is at least the high-only objective for mu, since its high moments are unchanged. Conversely fix any nu in (1). Complete the low moment differences by adding lambda on the source and kappa on the target using the descending procedure of Theorem 1. The high discrepancies and target objective are unchanged, and the low discrepancies become zero. Taking the two infima gives (2).

An independent primal proof clarifies simultaneous optimization: let lambda_t put mass t on every nonempty low face. The boxed feasible coefficient set is compact and nonempty. Every G in it has G(D)<=0 on low D. Its objective mu G+t sum_{D in Q}G(D) is therefore nonincreasing with t and bounded below at its optimum by V_C^H(mu). Along a sequence of maximizers as t tends to infinity, compactness yields a convergent subsequence. The negative low sum must tend to zero (otherwise the objective tends to minus infinity, contrary to G=0 being available). Each low value of the limit is zero, hence each low coefficient is zero. The limiting optimal values are at most the high-only optimum, since the extra term was nonpositive. This proves (2) also via a single global penalization, not sequential repair.

Important limitation: V_C^H(mu)<=V_C(mu). Requiring (1) to pay the whole canonical excess is stronger than the original averaged (R). Equality in (2) does not say that the unaugmented canonical measure is worst, nor does it provide the necessary lower bound for either optimum.

## 4. Reduced global cone and exact ratio optimization

Restrict source masks to H and target masks to T containing at least one member of H. Let A_{D,T}=1_{D subset T}, D in H. In the exact-matching problem the square submatrix on source masks is triangular with diagonal one under cardinality order. Its inverse is Boolean Möbius inversion on the upward family. Explicitly the source mass forced by a target law is

mu(D)=sum_T nu(T) b_T(D),
b_T(D)=sum_{E in K: D subset E subset T} (-1)^|E-D|.                         (3)

Indeed every E appearing here is high, so no low information is needed. The condition mu>=0 is essential. The original inequality is equivalent to nonnegativity of

sum_T nu(T) [U(T)-sum_{D in H} b_T(D)L(D)]

on the cone nu>=0, sum_T nu(T)b_T(D)>=0 for every D in H. This is a global constraint on all interacting high moments, not a local sign requirement on b_T.

If L is not identically zero, normalize mu L=1 and minimize nu U subject to A mu=A nu. The optimum is at most the value at any single overloaded feasible face with nu=mu, and is attained by finite LP. There is a basic optimal solution with at most |H|+1 positive variables in the two measures together (rank of the equality matrix at most |H|+1); equivalently one can remove dependent positive columns without increasing the objective. Then (M) holds iff that optimum is >=1. This normalization permits a direct ratio search instead of repeated clipping of certificates. It places no fixed bound on rank or on |H|.

## 5. A global exact gluing class

**Theorem 3.** Suppose P is covered by ordered blocks P_1,...,P_k, each of whose induced complexes admits an exact certificate for the restricted prices and the same core s. Suppose every high feasible face is contained in at least one block, and

W(P_j intersect union_{i<j} P_i)<=d for j>=2.                              (4)

Then the full complex admits an exact certificate.

Proof. Sum the local certificates, evaluated at B intersect P_j. Each monomial is feasible in K. For a fixed target B, and two subsets C,D of B with W(C intersect D)<=d, one has

(W(C)-d)_+ +(W(D)-d)_+ <= (W(C union D)-d)_+.

If both terms are positive this follows by subtracting the overlap (at most d); otherwise it follows from monotonicity. Apply this inequality successively using (4) and the upper bounds of the local certificates. This spends the target hinge only once. On a feasible B all restricted certificates are nonnegative. If L(B)>0, B is high and lies in one block; its local certificate pays L(B) in full. Otherwise nonnegativity is sufficient. The coefficient norm 3 follows from Theorem 1, independently of the number of blocks. QED.

This is an exact global result without rank restrictions, also valid for downward complexes beyond threshold complexes. The overlap and containment hypotheses are genuine restrictions; no argument that every arithmetic threshold complex satisfies them has been obtained.

## 6. Obstruction: all unrooted binary comparisons do not imply (M)

A tempting global route is to use the binary result on every subuniverse and then interpolate prices. The following exact rational example disproves that implication, even with matching singleton moments and feasible source masks.

Use four labels, costs all 1/4, core zero, prices (1/2,3/4,2/5,2/5). Let C={1,3,4}. Give the source unit masses at C and C union {2}, plus two empty masses. Give the target unit masses at {2} and the three pairs from C. Both masses are four, and each singleton moment agrees.

For an arbitrary subuniverse S write k=|S intersect C|, b=1_{2 in S}. Its source binary cap-two sum is min(k,2)+min(k+b,2). The target binary cap-one sum is b plus 0,2,3 according as k=0,1,>=2. Direct comparison in these three cases proves every one of the 16 binary inequalities. Yet for the stated fractional prices,

mu min(W,2)=13/10+2=33/10,
nu min(W,1)=3/4+9/10+9/10+4/5=67/20.

The strict unnormalized gap is 1/20 (normalized 1/80). Thus even the conjunction of all unrooted binary tests is inadequate. The pair does NOT match high moments (e.g. the full mask); this is not a counterexample to (M). Rooted comparisons or additional high-moment constraints are not refuted.

## 7. Obstruction: arbitrary fixed moment order is insufficient

For every fixed integer k>=1, take integer R>=2, nodes t=(0,1,R,2R,...,kR), and signed weights

c_j=(-1)^(k+1)/prod_{l != j}(t_j-t_l).

Lagrange interpolation, by comparing the highest-degree coefficient of a polynomial of degree at most k interpolated on k+2 points, proves sum_j c_j t_j^d=0 for d=0,...,k (use t_j^0=1 even at zero). The signs at nodes 0 and 1 are respectively positive and negative. Put positive weights into mu and negative absolute weights into nu. Their masses agree. For fixed k and R tending to infinity, |c_1| is asymptotic to 1/(k! R^k), and each |c_j| at a node >=R is O_k(R^(-k-1)). Therefore

nu min(t,1) >= |c_1| > 2 sum_{j>=2}|c_j| >= mu min(t,2)

for sufficiently large R. Normalize by their common mass.

Realize these count laws as exchangeable Boolean laws on N=kR labels by selecting a uniform subset of the prescribed size. For each fixed D with |D|<=k its inclusion moment is E binom(t,|D|)/binom(N,|D|), so all moments of order at most k match. Take all costs 1/N and all prices one. Every source mask is feasible, but the desired integrated comparison fails if higher moments are ignored. This is an analytic family for every k, not an extrapolation from numerical tests. It does not contradict the full binary certificate, which uses moments beyond any fixed k when needed. It also does not refute an arithmetic truncation accompanied by a justified uniform tail bound.

## 8. Obstruction: diagonal target and maximal-load ratio

Even with all feasible moments matched, the optimal target penalty can be strictly smaller than the source's own penalty. Let m>=3 unit-price labels have cost 6/17, and a single label f of price v in (0,1) have cost 4/17. The source law has mass 1 on a uniformly chosen pair of unit labels together with f. The target law has mass a=1/binom(m,2) on all m unit labels together with f, and mass b=2-ma on a uniformly chosen singleton unit label together with f. Add mass a+b-1>=0 at {f} on the source.

Every feasible mask contains at most two unit labels. For each unit pair, with or without f, both moments are a. For each unit singleton, with or without f, the moments are 2/m. The f moment is a+b on both sides. The masses agree as well. This verifies ALL feasible moments exactly. The source excess is v and the target penalty is

a(m-1+v)+bv = 2v+2(1-v)/m.                                                (5)

The maximal feasible price is Hmax=2+v. For m=5, v=1/4, multiplying the masses by four yields source excess 1 and target penalty 16/5, less than the conjectural stronger ratio (Hmax-1)/(Hmax-2)=5 and less than the source's own penalty 5. Thus the ratio optimum need not be achieved by the diagonal target nu=mu. For fixed v, (5) tends to 2v, and the ratio tends to 2, not to a violation of (M). This illustrates a genuine global trade among several target ranks that a diagonal argument would miss.

## 9. Canonical robust transfer and fixed gap

Theorem 1 implies that a proof of (M) would automatically give high-only coefficients with base 3. Alternatively a proof of (1) >= mu L-o(mass(mu)) for the canonical measures with a fixed coefficient base would suffice by the earlier signed transfer. In particular the reciprocal coefficient norm is bounded by exp(C K0) using the prior bounded active reciprocal mass K0. On each unsaturated core h choose a single high-only polynomial. It vanishes identically on every low-load mask, including all target masks at load <=1. On excluded canonical rows use the same exponential-rank-tail bound as in the prior transfer, not a claim that the polynomial is nonnegative on infeasible rows. Saturated cores use their previously separate payment.

Writing V_h=V_C^H(mu_h), the prior transfer gives the conditional estimate

Phi_A(Z) <= 2n - S_A + sum_h (mu_h L_h - V_h) + e(c)M + o_c(M),

where S_A is the full nonnegative source-selection slack subtracted once, and e(c)->0 in the prescribed order of limits (fixed C,K0 and positive density). This is the old signed-transfer argument applied to a globally restricted optimization, not a new estimate of its value. A fixed positive gap would require the sum of the optimized deficits to exceed epsilon n+S_A minus the transfer error. I have not established a contradiction to that requirement. In particular neither the high-only reduction, the gluing theorem, nor the finite checks justify claiming a uniform o(n) error for arbitrary canonical sources.

## 10. Verification and status

Exact rational Wolfram checks are in ../../code/wolfram/verify_708_global_high_moment_cone.wl and ../../results/global_high_moment_cone_output.txt. All singleton and binary subset inequalities in section 6 were verified; the fractional gap is 1/20. Section 7 was checked at R=20 for k=1,...,6 as a supplement to the analytic proof. Section 8 moment and objective identities were checked at m=5,v=1/4. An exploratory floating-point LP screen on 18 nine-label systems and a small two-type count grid suggested the stronger maximal-load ratio in the former and found the exact family in section 8 in the latter; the floating-point outputs are not proof certificates. No exhaustive computation or independent full-chain verification is claimed.

| Claim | Status |
|---|---|
| Eliminate all low feasible moments and coefficients, exactly | PROVED |
| Global boxed robust augmentation identity | PROVED |
| Reduced cone and ratio LP, arbitrary rank | PROVED |
| Exact gluing under (4) and high-face coverage | PROVED |
| Unrooted binary interpolation as a sufficient premise | REFUTED |
| Fixed-order moment matching alone as a sufficient premise | REFUTED for every fixed order |
| Diagonal target / stronger maximal-load ratio | REFUTED |
| Universal high-only (M), or canonical robust (R) with vanishing error | OPEN |
| Stage 4 | OPEN |

No changes to previous reports. No examination of the independent repository. No stage-5 work.
