# Stage 4.5: decomposition rigidity, fractional hyperforests and signed cycle compensation

30 November 2026. **Substage 4.5 remains OPEN.** Continuation of [overlap compensation](../04-certificates/erdos708-overlap-compensation.md) at fd3223afa9a757e0abdd96848d26c36e7a35d7f0. We prove an arithmetic obstruction to universal decompositions using only uniform/free-simplex blocks, a quantitative giant-block theorem for arbitrary fractional families with vanishing overlap tax, and an alternative tax-free signed gluing theorem for fractional hyperforests with no vertex multiplicity bound. A cycle-based compensation extends the latter to general incidence families with controlled cycle coefficients. On the obstructing arithmetic example an explicit signed reserve does suffice, even though its unsigned block-coverage deficit stays macroscopic. No universal existence theorem for the requisite families on all hypothetical fixed-gap witnesses is obtained. No independent repository or its certificates were inspected; no stage-5 or finite g(9),g(10) work.

## 1. Notation and scope

We use the exact certificates, core normalization, canonical measures mu_h, reciprocal mass lambda, source slack S_A, fractional coverage deficit E_total, overlap tax O_total and the bounded-coefficient arithmetic transfer of the preceding report. These results are inputs, not rederived or independently audited. For a finite label set P with costs x_p in (0,1] and normalized prices u_p in [0,1], K consists of subsets of total cost <=1. Write W(B)=sum_B u_p, U(B)=(W(B)-1)_+, L(B)=(W(B)-2)_+. An exact certificate G is supported on feasible nonempty monomials, has G<=U on all masks and G>=L on K. It has coefficient base 3, and its singleton coefficients vanish at zero core, since G({p})=0.

For fractional blocks P_j with weights alpha_j in [0,1], write
t(D)=sum_{j:D subset P_j} alpha_j,
Delta=max(1,max_p sum_{j:p in P_j}alpha_j).
For a layer v in (0,1] use the active blocks alpha_j>=v, in the chosen order, and C_{j,v}=P_j intersect union of the earlier active blocks. All statements about layers are ordinary finite sums, since the active family changes only at finitely many endpoints.

The exact core parameters are c>0, eta=sqrt(c), Ucut=M^c, V_U=prod_{p<=Ucut}(1-1/p), moderate smooth h<=M^(eta/2), costs x_p=log p/((1-eta)log M). As before limits are taken at fixed sufficiently small c, then M to infinity, then c to zero, unless specified otherwise. Positive density is bounded below. We do not assume the previous independent density thresholds.

## 2. A canonical obstruction to uniform/free-simplex decomposition

Take the active sets
S={p prime: M^(26/100)<p<=M^(27/100)},
H={p prime: M^(34/100)<p<=M^(71/200)},
P=S union H,
and price z_p=3/4 on P, zero elsewhere. Use c small enough that eta<1/100. All active labels are cheap (x_p<1/2), no four active occurrences counting multiplicity can divide a canonical integer <=M, and every triple except an HHH triple has product <=M^.98. Every HHH triple has product >M^1.02. Thus every distinct mixed triple is feasible, and its canonical occurrences have exactly those three active labels, all squarefree. The smooth core has price zero. The same statements hold for SSS triples.

Let a=lambda(S), b=lambda(H), K0=a+b, m_p=1/p, m_* = max_p m_p. By prime Mertens,
a -> a0=log(27/26)>0, b -> b0=log(71/68)>0, m_* ->0.
The mixed triples D have total reciprocal mass
T_mix=e_2(S)b+a e_2(H) -> (a0^2 b0+a0 b0^2)/2 >0,
where e_2 is the distinct reciprocal pair sum.

For each moderate exact h, the canonical measure of the exact profile D, for mixed D, satisfies uniformly
mu_h({D})=(1+O(e(c))+o_c(1)) M V_U/(h prod_{p in D}p).              (1)
Indeed the exact core bank counts Ucut-rough integers on a quotient interval of length M/(h prod D) >=M^(eta/2). The retained external product cutoff holds, and no other active occurrence can be present. This is precisely the previous two-sided exact-core transfer estimate, now with no exclusion loss at these triples. Also V_U sum_{moderate h}1/h=1-O(exp(-eta/(2c))) using the previous geometric smooth-core Rankin estimate.

**Theorem 1 (restricted decomposition obstruction).** Suppose every block's induced complex is a uniform cardinality complex or a join of a free simplex and a uniform complex. For any families, allowed to depend on h, with uniformly bounded Delta, the unsigned coverage deficit satisfies E_total>=c0 M for an absolute c0>0, for sufficiently small c and sufficiently large M.

Proof. A block containing at least four S labels and three H labels has rank three, contains feasible SSS triples and infeasible HHH triples, and has no free (cone) vertex: for each vertex there is a feasible SSS triple avoiding it, which cannot be extended by that vertex. Consequently it is neither uniform nor a join with a nonempty free simplex. Thus every allowed block has at most three S labels or at most two H labels. Write a_j=lambda(P_j intersect S), b_j=lambda(P_j intersect H). Each min(a_j,b_j)<=3m_*.

The weighted number of mixed triples covered, with multiplicity, in reciprocal measure is at most
sum_j alpha_j (a_j^2 b_j+a_j b_j^2)/2 = O(m_* Delta K0^2).            (2)
For example if a_j<=3m_* then a_j^2 b_j+a_j b_j^2<=3m_* K0 b_j; in the other case use 3m_* K0 a_j. The sum of alpha_j(a_j+b_j) is <=Delta K0. On each exact mixed triple D, the full L=1/4 while all proper subsets have L=0. Hence E(D)=(1/4)(1-t(D))_+. The reciprocal weighted uncovered deficit is at least (T_mix-O(m_* Delta K0^2))/4. Multiply by (1), sum over h, and use the smooth-core mass estimate. The claimed positive absolute lower bound follows. QED.

The result holds even without requiring a small overlap tax. It refutes universal geometry-only coverage by the stated structural block classes, not by all certified complexes (the entire rank-three complex is already covered by the earlier four-factor theorem). To make the distinction from a fixed-gap counterexample explicit, take I=[1,M] and A all integers divisible by an active prime, with M adjoined if necessary. Then rho has a positive lower bound and is <1/2 for large M (union bound and two-term Bonferroni). Phi_A(Z)=sum_[1,M] min(Z,1)>0, but Phi_A(Z)<=n. In particular this is a genuine positive-density canonical positive witness, **not** an example with Phi_A(Z)>(2+epsilon)n. It cannot disprove a theorem restricted to such counterexamples.

## 3. Giant-block rigidity for arbitrary fractional incidence

The next bound makes no assumptions on certification or uniformity of the blocks. Fix a positive reciprocal measure m on P=S union H with a,b>0 as above and let all mixed triples be the test family. Let
D0=sum_{D mixed} m(D)(1-t(D))_+,
q=int_0^1 sum_active j lambda(C_{j,v})^2 dv,
Bmax(v)=max_active j lambda(P_j) (zero for no blocks).
Here m(D)=prod_{p in D}m_p, K0=lambda(P).

**Theorem 2.** Put bmin=min(a,b)-2m_*>0. Then
K0-int_0^1 Bmax(v)dv
 <= [sum_p m_p^2+6(D0+K0 q/6)/bmin]/K0 + sqrt(Delta q).             (3)

Proof. Let k_D(v) count the active blocks containing a mixed triple D. Every occurrence beyond its first is in an incremental overlap containing D. Thus
int sum_D m(D) (k_D(v)-1)_+ dv <= int sum_j lambda(C_{j,v})^3/6 dv <= K0 q/6.
The integrated reciprocal mass R of mixed triples contained in no active block is at most D0+K0 q/6, by the identity
1-int 1_{k_D>0}=1-t(D)+int(k_D-1)_+.
At each layer let N(v) be the reciprocal weight of unordered distinct pairs contained in no active block. Every such pair can be extended to a mixed triple with third-label mass >=bmin: choose a label from the opposite band for same-band pairs, and any distinct third label for cross-band pairs. Each resulting triple has no covering block, and is counted at most three times. Consequently int N<=3R/bmin.

Let A(v)=sum_active lambda(P_j)^2 and Q(v)=sum_active lambda(C_{j,v})^2. The total reciprocal weight of all pairs is (K0^2-sum_p m_p^2)/2. The weight of covered pairs is at most A(v)/2 by summing over blocks. Hence
K0^2-sum_p m_p^2-2 int N <= int A.
On the other hand
A(v)=sum_j lambda(P_j)lambda(P_j minus C_{j,v})+sum_j lambda(P_j)lambda(C_{j,v})
 <= K0 Bmax(v)+sqrt(A(v)Q(v)).
The newly encountered parts are disjoint, and the second estimate is Cauchy-Schwarz. Integrating gives int A<=K0 int Bmax+sqrt((int A)q). Finally int A<=K0 sum_j alpha_j lambda(P_j)<=Delta K0^2. Combine all bounds and divide by K0. QED.

On the arithmetic example apply (3) separately for each h and average with weights V_U/h. Formula (1) gives sum_h (V_U/h)D0_h <= O(E_total/M); since all labels cheap, O_total is exactly the corresponding average of q_h. By Cauchy-Schwarz and sum_h V_U/h<=1, bounded Delta and E_total=o(M), O_total=o(1) force
sum_h (V_U/h) int_0^1 [K0-Bmax_h(v)] dv=o(1).                       (4)
The moderate core mass tends to one in the stated limit. Therefore for almost all weighted core/layer choices the family contains a block whose omitted reciprocal mass tends to zero (use Markov's inequality for each fixed omission threshold). This is a quantitative obstruction to trying to divide this pair-rich region into genuinely smaller blocks while keeping the two unsigned residuals negligible. It is not a statement that the giant block is uncertifiable.

### A tree version without the quadratic tax

For an unweighted block family with the running intersection property on a tree, form the graph on P in which a pair is adjacent when some block contains it. Every clique lies in a block: the connected subtrees of bags carrying its labels intersect pairwise and therefore have a common node (root the tree, take the deepest of the highest nodes of the subtrees). This graph admits a perfect elimination order by stripping leaf bags, eliminating their private vertices, then removing redundant leaves. A private vertex's remaining neighbors all lie in its leaf bag. Let omega be the maximum reciprocal mass of a block. For each vertex in this order, its later neighbors have mass at most omega. If T_i is the total mass of labels later than i, the weight of missing pairs is >=sum_i m_i (T_i-omega)_+. Comparing this right-endpoint sum with the integral of (t-omega)_+ on [0,K0] gives
N >= (K0-omega)^2/2-K0 m_*.
Indeed the function is 1-Lipschitz and the mesh is <=m_*. With mixed-triple coverage tending to full, the extension argument above yields N=o(1), so omega=K0-o(1). This conclusion applies also layerwise if each active family separately has a running intersection tree. Merely deleting inactive bags from a tree need not preserve that property, so no assertion for all weighted trees is made.

## 4. Alternative: fractional hyperforest certificates without overlap tax

**Theorem 3.** Suppose a family of certified blocks at normalized prices has weights alpha_j>=0 satisfying the following inequalities for every nonempty subset S of the universe:
sum_j alpha_j (|S intersect P_j|-1)_+ <= |S|-1.                       (F)
Then for every fractional price vector u in [0,1]^P and every mask B,
sum_j alpha_j U(B intersect P_j)<=U(B).                               (5)
Conversely (5) for every such price vector implies (F).
For exact local certificates G_j at the actual prices the sum G=sum_j alpha_j G_j is a target minorant, nonnegative on feasible profiles, with coefficient base 3 independent of vertex multiplicity.

Proof. Necessity follows by taking binary prices supported on S and mask containing S. For sufficiency restrict to B and consider the prices as variables. If their total is <=1 all terms vanish. On the polytope {0<=u_i<=1, sum u_i>=1}, the excess of the left side over the right in (5) is convex because the right side is affine there. All vertices are binary: if at least two coordinates are fractional a two-sided sum-preserving perturbation exists; if exactly one is fractional either the sum constraint is slack or an integral sum constraint forces that coordinate integral. Thus the maximum is bounded by the maximum over binary vectors, which is <=0 by (F).

The local minorants now sum to a single valid minorant. Each exact local certificate is nonnegative on feasible masks and has zero singleton coefficients. For every distinct pair p,q, (F) with S={p,q} gives sum_{j:{p,q} subset P_j}alpha_j<=1. Thus the sum of participating weights for any nonempty monomial of degree at least two is <=1. The individual coefficient bound 3^|D| transfers unchanged to G. QED.

This is a universal-in-rank gluing criterion, not an assertion that every canonical hypergraph admits a fractional hyperforest covering its excess. It allows arbitrarily large vertex multiplicity, e.g. a star of two-label blocks. An integral block incidence forest (bipartite graph of labels and blocks) satisfies (F) by counting edges and vertices in the subgraph induced by S and the blocks incident to S. Fractions are genuinely allowed; the triangle of three pair blocks of weight 2/3 each satisfies (F).

At core s, use the earlier normalization d=1-s, u_p=min(w_p/d,1), b_p=(w_p-d)_+ and lift G by sum_{p in B} b_p+dG, adding the singleton payment only once. The coefficient base remains 3. With the notation of the previous report a direct signed arithmetic estimate is
Phi_A(Z) <= 2n-S_A+
 sum_h d_h [mu_h L -sum_j alpha_{h,j} mu_h G_{h,j}]
 +e_{K0}(c)M+o_c(M).                                                 (6)
Here the L and G in brackets use normalized prices. This follows by the earlier bounded-norm transfer and its disjoint saturated-core payment, and the inequality L_s<=sum b_p+dL. Crucially the bracket is signed: retain all reserves G_j-L_j, not just the unsigned E. No overlap penalty and no Delta appear in (6). The same statement gives a direct robust lower bound V_3(mu)>=mu G at zero core, and its normalized lift at other cores.

For every block with uniform rank odd and >=3, choose the unanchored parity certificate from the previous projection theorem. Its feasible values on pairs equal U({p,q}). For any measure mu supported on K it therefore gives the lower bound
mu G_j >= sum_{p<q in P_j} e_pq m_mu(pq)
 -sum_{p<q<r in P_j} (e_pq+e_pr+e_qr) m_mu(pqr),                       (7)
where e_pq=(u_p+u_q-1)_+. On an exact pair in the block the first sum pays e_pq; when the block has >=3 present labels, each present pair belongs to at least one present triple, so the right-hand pointwise expression is <=0, while G_j>=0. Empty and singleton masks have zero right-hand side. This proof applies at every rank. Formula (7) is one explicit source reserve usable in (6), without spending any additional target hinge.

There is also a rigidity statement for the unsigned variant of (F): on the two-band example, E=o(M) forces a nearly full block already from pair capacity. In reciprocal measure, average over cross pairs p in S, q in H the deficit over all third labels r. Each mixed triple is counted twice; hence some cross pair has third-label deficit o(1) when D0=o(1). For this pair the total weight of blocks containing it is <=1 and t({p,q,r})<=1. Summing over third labels gives
sum_{j:{p,q} subset P_j} alpha_j lambda(P_j) >= K0-2m_*-o(1).
Some participating block has mass >=K0-o(1). This proof can be averaged over moderate cores, or applied on cores with small D0. It is not an obstruction to the signed estimate (6).

## 5. Cycle compensation for arbitrary incidence

The following generalizes the tax-free criterion in a different way than the earlier quadratic overlap majorant. Work first with an integral active family, and use its bipartite incidence graph. A simple cycle gamma has a set R_gamma of distinct label vertices, of size >=2. Choose for each cycle a nonempty feasible subset D_gamma of R_gamma (always possible using a singleton; choose the whole cycle label set when feasible). Define
C(B)=sum_gamma (prod_{p in R_gamma}u_p) 1_{D_gamma subset B}.           (8)

**Theorem 4.** For every B,
sum_j U(B intersect P_j)-U(B)<=C(B).
Consequently sum local G_j minus C is a feasible-monomial target minorant. Its canonical residual can be kept signed. In particular no correction is needed for an incidence forest.

Proof. For binary prices on a subset S of labels, take the induced incidence graph on S and the blocks meeting S. If it has e edges, b block vertices and k connected components, the excess on the left equals e-b-(|S|-1)=r_cycle-k+1 for nonempty S, where r_cycle=e-(|S|+b)+k is its cycle rank. This is <=r_cycle, which is at most the number of simple cycles present (take fundamental cycles of a spanning forest). Empty S has zero excess.

For general prices on B use sum-preserving dependent rounding: repeatedly select two fractional coordinates and randomly move to either endpoint of their constant-sum segment with probabilities preserving both means. When at most one fractional coordinate remains, round it independently with its given mean. The final binary subset T has marginal probabilities u_p and cardinality floor(W(B)) or ceil(W(B)), so E U_binary(T)=U(B) since the hinge has its kink at an integer. Local hinge convexity gives U(B intersect P_j)<=E (|T intersect P_j|-1)_+. Moreover for every D subset B, Pr(D subset T)<=prod_D u_p: the product of those coordinates is concave along a rounding segment if both changed coordinates belong to D, affine if exactly one does, and constant otherwise; the final single-coordinate step preserves its expectation. Take expectations in the binary cycle bound. A cycle present in the rounded graph requires R_gamma subset T; its probability is at most prod_R u_p if R_gamma subset B, and zero otherwise. Replace its indicator by the feasible proxy 1_{D_gamma subset B}, yielding (8). This proves the claimed target bound with no extra use of the target penalty. QED.

Integrate this construction over the active families in fractional layers, or more generally any probability distribution of active subfamilies. The local participation weights are the inclusion probabilities. If the total participating weight of blocks containing any pair is bounded by B0>=1, and each integrated tax coefficient on D is <=C1^|D| for a fixed C1>=1, the integrated polynomial has coefficient base at most 3B0+C1+1 after the usual core lift. The pair bound suffices because the normalized local singleton coefficients vanish. Thus the earlier signed transfer applies without bounding vertex multiplicity. For retained canonical measures the cycle-tax expectation has the direct bound
mu_h C <= (1+e(c)+o_c(1)) M V_U/h *
 sum_gamma (prod_{p in R_gamma}u_p)/(prod_{p in D_gamma}p),            (9)
and the analogous integrated bound for fractional layers. This is just the exact-core moment upper bound on the feasible proxy. When cycle supports are feasible, the tax is of their full reciprocal order, not the quadratic tax of every incremental overlap. There is no claim of a universal bound on the number of cycles or on their proxy coefficient multiplicities. These are explicit restrictions for using the arithmetic transfer; the target inequality itself has no such restrictions. An alternative is to optimize the signed mean of the actual tax polynomial rather than the upper bound (9).

## 6. A reserve that bypasses the arithmetic obstruction

Return to the two bands in section 2. There is a particularly simple tax-free certificate which bypasses the unsigned coverage failure without using the earlier four-factor construction. Use the single block S of uniform rank three (all triples feasible, no four feasible), with the parity certificate whose values on feasible masks of ranks 0,1,2,3 are respectively 0,0,1/2,1/4. It has coefficient 1/2 on S-pairs and -5/4 on S-triples by inversion, and zero singleton coefficients. Its target bound also follows directly: at a mask with k S-labels it equals (1/2) binom(k,2)-(5/4) binom(k,3), which for k>=4 is negative; for k<=3 the bound is immediate.

On J=[1,M], the number of rows with exactly two S labels equals the second factorial moment minus three times the third, since rank <=3. Distinct S-pair and S-triple products are <=M^.81; floor errors sum to o(M) since the number of primes in S is <=M^.27. Hence
(1/M) sum_J G_S >= a^2/4-a^3/4+o(1).
The full capped load agrees with (3/4) times the distinct active rank except on O(M sum_{p in P}1/p^2)=o(M) canonical rows; all canonical loads bounded by three. Thus
(1/M) sum_J (Z-2)_+ <= (a+b)^3/24+o(1).
In the limit a0>=1/27, a0<=1/26, b0<=3/68 and a0+b0<1/12. The difference is bounded below by the strictly positive rational
(1/27)^2(1-1/26)/4-(1/12)^3/24 = 1483/4852224.
The polynomial uses only products of two and three S primes. Counts of each such divisor on J and on any length-M positive I differ by at most one, so its total discrepancy is O(M^.81)=o(M), uniformly over shifts. On every target row G_S<=U(first-price load) <=(Z-1)_+. Combining yields
Phi_A(Z) <= 2n-S_A-(1483/4852224) M+o(M)                             (10)
for arbitrary A in this family. This illustrates actual signed payment, not just a condition for payment. All mixed triples contribute to the unsigned deficit for the single block, yet the reserves on S-pair profiles more than compensate. This special example is not claimed as the general solution. The prior four-factor result also covered its rank; the new purpose of (10) is to establish that the specific obstruction to unsigned decomposition can be bypassed by signed block reserves.

## 7. What remains and verification

Theorems 1-2 show why a universal theorem using only the simplest structural blocks and small unsigned overlap can fail even in a real canonical arithmetic distribution: coverage may be impossible or require a nearly full block. They do not prove failure for arbitrary certified blocks or for hypothetical fixed-gap witnesses. Theorems 3-4 are valid for arbitrary ranks and arbitrary fractional prices. The exact signed formula (6) is a new way to avoid singleton multiplicity and to spend the target hinge only once. We have not proved that for every fixed-gap witness there is a fractional hyperforest with enough signed value, or a more general controlled cycle family whose signed residual minus S_A is o(n). In particular no universal 4.5 closure or sufficient universal alternative for 4.6 is claimed.

Exact Wolfram evaluations checked the nonuniform no-cone shape, all eight fractional hyperforest binary constraints for the triangle, 125 rational price vectors for the fractional inequality and cycle bound, a rational weighted-layer instance of the giant-block inequality, and the reserve's strict rational margin. The finite computations are supplements; the theorems above have analytic proofs. Wolfram emitted undefined-global-name warnings on two evaluations; the initial first run also emitted a ClearAll string-pattern warning, so it was rerun without ClearAll with identical exact results. Outputs and corrected code are included. No full independent proof-chain audit or exhaustive search performed.

| Claim | Status |
|---|---|
| Uniform/free-simplex unsigned decomposition obstruction on canonical arithmetic data | PROVED |
| Quantitative giant-block rigidity under bounded multiplicity and small unsigned residuals | PROVED |
| Junction-tree rigidity under stated running intersection hypotheses | PROVED |
| Fractional hyperforest characterization for price-uniform hinge payment | PROVED |
| Tax-free signed canonical gluing without vertex multiplicity restriction | PROVED using previous transfer |
| Feasible-proxy cycle compensation, with norm condition for transfer | PROVED |
| Explicit signed reserve bypasses the two-band obstruction | PROVED |
| Universal existence of adequate signed families on all fixed-gap witnesses | OPEN |
| Substage 4.5, stage 4 | OPEN |

Previous materials preserved. No literature priority claim, no work on the independent repository, stage 5, g(9), or g(10).
