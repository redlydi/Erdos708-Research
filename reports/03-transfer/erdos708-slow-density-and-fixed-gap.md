# Arbitrarily slow vanishing density and a fixed-gap reduction at positive density

30 November 2026.

**Result:** the missing near-dense range is covered: a written proof gives the dual coefficient two for t=log(M/n)→infinity with t<=2 log log M, with no lower bound on the rate of divergence. Together with the preceding capped-atom theorem and the independent sparse theorem, this covers every vanishing density (conditional on those preceding proofs). The constant-positive-density problem below the independent dense threshold is not solved. A fixed-gap witness can be reduced to prices bounded away from zero, and it must have a nonnegligible intermediate-prime price mass. The latter reduction uses the size of the alleged gap, not just positivity.

## 1. Notation, dependencies, and scope

Let J=[1,M]∩Z, I any positive interval of M consecutive integers, A⊆J with n distinct entries, L=log M, D=log L, t=log(M/n), rho=n/M. Prices 0<=z_p<=1 (p<=M) define X(v)=sum z_p v_p(v), and F(x)=(x-1)_+. Write P_I(V)=sum_{b in I} F(V(b)), Phi_A(V)=sum_{a in A}V(a)-P_I(V). Use the full-base cap
\[
 Z(v)=\sum_{p\le M}w_p(v_p(v)),\qquad w_p(j)=\min(jz_p,1).
\]
The exact inequality Phi_A(X)<=Phi_A(Z) was proved in [capped prime-power atoms, §2](erdos708-capped-prime-power-atoms.md). It follows because F(X)-F(Z)=X-Z and X-Z is a nonnegative linear combination of level divisibility indicators whose target totals dominate the source totals. This works for arbitrary shifts and arbitrary target valuations. In fact the same argument caps any nondecreasing nonnegative per-base price function starting at zero, not only a linear function. We read the current capped-atom, [second maximum](erdos708-second-maximum-payment.md), and [square-root adaptive](erdos708-density-adaptive-square-root.md) reports. Their sparse-range theorem and ordinary LP rounding are used for gluing; the new near-dense argument checks the necessary analytic inputs at its own scale. Standard sieve inputs are the dimension-one fundamental lemma, the elementary upper Selberg sieve, Mertens and Chebyshev estimates as in the cited reports. No independent audit of the full prior proof chain or the independent sparse and dense proofs has been performed.

We first prove
\[
 \boxed{t\longrightarrow\infty,\quad t\le2D
       \quad\Longrightarrow\quad \Phi_A(X)\le 2n+o(n).} \tag{1}
\]
All errors below are uniform over shifts, A and price vectors along the stated sequences. This covers the previously missing slowly diverging deficits. The constant-density results in §§9–10 are independent reductions, not a proof of the universal theorem.

## 2. Bounded weighted mean and exponential moment

A useful sharpening of the ordinary entropy budget (cf. [Denis, RESIDUAL_GAP](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/density_and_gluing_2026_11_26/RESIDUAL_GAP.md)) follows directly for capped weights.

Assume rho<=1/2 and Phi_A(Z)>=0. If rho>1/2, the full interval cover or total level domination already gives Phi_A(X)<=M<2n. Put
\[
 d_{p,j}=w_p(j)-w_p(j-1)\ge0,\qquad
 \mu_p=\sum_{j\ge1}d_{p,j}/p^j,\qquad \mu=\sum_{p\le M}\mu_p.
\]
All d_{p,j} sum to <=1 for each p. Thus on uniform J, E Z=mu+O(pi(M)/M)=mu+o(1). This includes j with p^j>M: their floor count is zero and the same bound by one applies. Since w_p²<=w_p and for distinct bases the joint level probability is floor(M/(p^j q^k))/M<=1/(p^j q^k), E Z²<=mu²+mu. Initially mu<=sum_{p<=M}1/p=O(D); hence Var_J Z<=mu+o(1) uniformly.

Total interval Z is at least total source-J Z by level domination. Consequently
\[
 \Phi_A(Z)\le M-\sum_{a\in J\setminus A} Z(a).
\]
Cauchy-Schwarz applied to the indicator of A gives
\[
 1\ge(1-\rho)\mu-\sqrt{\rho(1-\rho)(\mu+o(1))}-o(1).
\]
For rho<=1/2 this bounds mu by an absolute constant (mu<=8 for sufficiently large M suffices). In particular the mean price is bounded irrespective of the speed of t.

Expand exp(Z) as a product of nonnegative divisor increments of exp(w_p). Its canonical mean is at most the Euler product of the corresponding reciprocal main terms. The increment of exp(w_p) is <=e times d_{p,j} by the mean value theorem. Thus
\[
 \boxed{\mathbb E_J e^Z\le e^{e\mu}=O(1).} \tag{2}
\]
Jensen implies for any subset C of J of size m>0,
\[
 \sum_C Z\le m\log(C_0 M/m)
\]
with an absolute constant C0. In particular P_I(Z)<=sum_A Z=O(n(1+t)). The same bound and Markov control price, not merely cardinality, on every exceptional source class below.

## 3. New parameters and exact profile estimates

Assume (1) and write B=1+t, ell=log B, kappa=ell^-2, lambda=B^-1. All statements are for sufficiently large M along (1). Set
\[
 U=M^{B^{-3}},\quad V=\log U=L/B^3,\quad
 H_*=U^{200\ell},\quad P_0=M^{\kappa/4},\quad
 V_U=\prod_{p\le U}(1-1/p)\asymp1/V.
\]
Then U is far larger than any fixed power of L because B<=1+2D; H_*=M^{o(1)}, H_*<P0, and kappa ell=o(1), ell³=o(t). Crucially V/L=B^-3 does not need to dominate any function of D.

Let h(a) be the full U-smooth part, s_h=Z(h), N=M/h. Discard only from the source the following two classes with aggregate Z-price o(n):

* External squares p²|a with p>U: there are O(M/U) rows, so (2) bounds their weight by O((M/U)log(C_1 U))=o(n) since log U=L/B³>>t.
* h(a)>sqrt M: using positive divisor increments,
\[
 \mathbb E_J h^{1/V}\le
 \prod_{p\le U}\frac{1-1/p}{1-p^{-1+1/V}}=O(1).
\]
The product bound follows by taking logs, using p^{1/V}-1<= (e-1)log p/V, and sum_{p<=U}log p/p=O(V); the higher-power correction is bounded. Markov gives O(M exp(-B³/2)) such rows; (2) makes their full price o(n).

Every retained source has N>=sqrt M and squarefree external factors. Its full external rank is <=B³. No exceptions are removed from I.

For R_U(K), the number of integers in a positive real half-open interval K of length H avoiding primes <=U, the standard estimates used in the previous reports are
\[
 R_U(K)\ll H/\log(2\min(U,H))\ (H\ge1),\quad
 R_U(K)\gg H V_U\ (H\ge U^{c_0}),\quad
 R_U(K)=(1+O(B^{-90}))H V_U\ (H\ge H_*). \tag{3}
\]
The integer c0>=4 is an absolute sufficiently large constant. The lower and relative estimates follow from the dimension-one fundamental lemma with fixed sufficiently large s or s=100ell respectively, sieve level U^s and divisor remainder <=1. At H>=U^(2s) the absolute remainder O(U^s) is negligible relative to HV_U, and the relative main term error O(e^-s) gives B^-90 in the second application. The upper estimate is the elementary Selberg upper sieve with level min(U,H^1/8), whose remainder O(H^1/2) is harmless. These are shift-uniform estimates for intervals, not for an assumed random target.

**Saturation.** For exact small profiles s_h>=1 the target hinge is linear in all external capped contributions. Compare the full profile count and each p-divisibility count p>U, p<=N/H_*, on J and I by (3) after dividing by h or hp. The source is externally squarefree; target capped contribution at p is at least z_p when divisible by p. At most one source prime p>N/H_*>sqrt N occurs, and it costs <=1. Summing across disjoint profiles and using the entropy budget O(nB) to absorb relative errors proves
\[
 \sum_{a:s_h\ge1}Z(a)-P_{\rm sat}(Z)\le2|A_{\rm sat}|+o(n). \tag{4}
\]
Discarded saturated source classes have negligible Z-price; target profiles are never removed. Write P_unsat(Z) for the complementary part.

## 4. Rare pools at the scale of the actual density deficit

Let S={p>U:z_p>kappa}, primes <=M. We show the part p<=P0 has reciprocal mass <exp(-t/(4k)), where k=ceil(2/kappa). Otherwise take a subset of reciprocal mass lambda0+O(1/U), lambda0=exp(-t/(4k)); here 1/U=o(lambda0). All products of k+1 such primes are <=M^.6 for large M. For distinct-prime k-fold divisibility the sum of counts on I is M times the elementary symmetric reciprocal sum with error O(M^.6), since distinct products are distinct integers. The repeated-choice loss in the kth symmetric sum is O(k²/(U lambda0))=o(1). Its main term is (1-o)lambda0^k/k!, and the (k+1)st sum is <=(lambda0+1/U)^(k+1)/(k+1)!.

Apply 1_{r=k}>=binomial(r,k)-(k+1)binomial(r,k+1) to the number r of these prime divisors at a target point. This gives at least M exp(-t/4-o(t)) points with Z>=k kappa>=2, because k log k=o(t) and t<=2D makes the floor error negligible. It contradicts P_I(Z)=O(M e^-t B). Therefore the claimed rarity holds, and is o(B^-1) since t/(k ell)→infinity.

Put this small part in E. Divide remaining significant primes into price bands of width kappa²; for each take its initial (smallest) segment of reciprocal mass lambda within 1/P0, or the entire band if it has smaller mass. Put those segments in E and the remaining primes in G. This gives
\[
 \mu(E)\ll B^{-1}\ell^4,\qquad
 \mu(S)\ll\log\ell,\qquad e^{\mu(S)}=\ell^{O(1)},\qquad
 \mu_{\rm all}=\sum_{U<p\le M}1/p=O(\ell). \tag{5}
\]
Here mu(F) means sum of 1/p over a prime set F. The bound for S uses Mertens on (P0,M] and the small-part rarity. Every regular prime p in G has a pool of smaller primes with price differing by at most kappa².

The previous second-maximum inequality now follows at this scale:
\[
 \boxed{\left(\prod_{i=1}^m p_i\right)p_{m-1}\le M
          \Longrightarrow \sum_{i=1}^m z_{p_i}\le1+\epsilon_M,\quad
          p_1\le\cdots\le p_m\in G,\ m\ge2,\quad\epsilon_M=o(1).} \tag{6}
\]
Repetitions in the test tuple are permitted. To check the scale, m<=4/kappa, so rounding down costs O(kappa). Replace each occurrence by a distinct smaller pool prime, with the replacement q of the largest occurrence declared the root. Let d be the product of the others. The reciprocal sum over choices of q,d is >=exp(-O(m ell+m log m))=exp(-o(t)); repetitions lose only O(m²/(P0 lambda)) relative mass. Now H=M/(qd)>=maxprime(d)>=P0. Count multiples of qd without extra E-primes <=maxprime(d) outside q,d. They number >=H(1-2mu(E))-1 by elementary union bounds. For fixed q the banks are disjoint because d specifies the first m-1 E-primes other than q. If the test weight exceeds 1+sigma, each bank has Z>=1+sigma/2 for large M. On each such point, at most Z/kappa roots can be credited and Z<= (1+2/sigma)F(Z). Therefore P_I(Z)>=M exp(-o(t)), contradiction to the new entropy budget. The contradiction holds for every fixed sigma>0 uniformly; this proves (6). No assumption about the distribution of prices in a target interval is made.

## 5. Root-family estimates and rank pruning

The following source-family comparison is the common-root lemma from the earlier adaptive reports. Its hypotheses here are for primes and squarefree source divisors. For a fixed unsaturated h, assign each selected row an anchor d|a/h with <=r primes in a set F0, root p|d of price >=theta>0, s_h+sum_{q|d}z_q>=1+sigma, and d²/p<=N/U^c0. For fixed h,p,d suppose actual assigned multiplicity is <=b0 NV_U/d. Then
\[
 |T|\ll_\sigma P_{\rm unsat}(Z)\theta^{-1}2^r e^{\mu(F_0)} b_0. \tag{7}
\]
Indeed C_d={b in I:h(b)=h,d|b} has size comparable to NV_U/d; for fixed h,p each pair has N/[d,d']>=U^c0 and intersection size O(NV_U/[d,d']). The elementary gcd sum for a fixed d is <=(2^r/d)e^mu(F0). Cauchy gives a lower bound for the union with reciprocal-size sum divided by that factor. Weight its union once by the root price z_p. At any target the credited roots are distinct bases, their weights total <=Z(b), and every credited point has Z>=1+sigma. Thus total charge is <=(1+sigma)F(Z)/sigma. Summing actual multiplicities proves (7) using one actual penalty. Arbitrary high target exponents are harmless.

Fix 0<delta<=1. Consider retained unsaturated source rows with Z>2+delta. First remove the rows with r_U>=C_delta ell at full price o_delta(n). In a dyadic strip m<=r_U<2m discard floor(eta r_U) cheapest external factors, eta=delta/64, losing <=eta Z. Discard further factors of price below theta=delta/(64 B³), losing <=delta/64 because r_U<=B³. Remaining load >2+delta/2. Balance remaining factors into two blocks by placing the next factor in the smaller current product. If d is either final block and p its largest prime, d²/p<=product of retained factors, by considering the last insertion into the larger final block (the smaller has d²<=product). One block saturates above 1+delta/4 with the core included. It is nonempty. With k=floor(eta m/2) there are >=k+1 omitted factors, hence the chosen anchor satisfies (7) for m sufficiently large. For fixed anchor, choose k omitted factors with product v; one more gives N/(dv)>=U. By (3) the conditional source count is <=C NV_U/(dv). Summing unordered k-subsets bounds b0 by C mu_all^k/k!. Since mu_all=O(ell) and k>=eta m/3 for m large, Stirling gives
\[
 2^{-2m}e^{-\mu_{\rm all}} k!/\mu_{\rm all}^k\ge B^{12}
 \quad(m\ge C_\delta\ell)
\]
on increasing C_delta (if mass zero, the strips are empty). The logarithm is at least k log(k/(e mu_all))-2m log2-mu_all. Use P_unsat<=O(nB), theta^-1=O_delta(B³). Each strip contains O_delta(n B^-8) rows, with price <=1+B³ because s_h<1. O(ell) strips suffice, so the total discarded full price is o(n). This proof does not use the old D-dependent moment.

Together with (4) and positivity this implies
\[
 P_{\rm unsat}(Z)\le2|A_{\rm sat}|+\sum_{s_h<1}Z(a)+o(n)=O(n\ell). \tag{8}
\]
For the equality apply the rank exclusion with margin 1; the other rows have Z<=3 or r_U=O(ell).

On the surviving overloads r_U<=C_delta ell, so insignificant external price costs <=kappa C_delta ell=o(1). Use Y(v)=s_{h(v)}+sum_{p in S,p|v}z_p on both sides; Y<=Z even on targets of high valuations. The significant rank r_S can further be compressed to O_delta(log ell) at full price o(n). Repeat the same strip pruning only on S (starting with Y>2+delta/2), using eta'=delta/128 and root price >=kappa, with omitted-factor reciprocal factor mu(S)^k/k!. Because mu(S)=O(log ell), choosing C'_delta gives factorial gain >=ell^12 for m>=C'_delta log ell. In (7) now P_unsat=O(nell) and kappa^-1=ell². Thus there are O_delta(n ell^-9) rows per strip, O(log ell) strips, price O_delta(ell) each. This proves the significant-rank claim. No restriction is imposed on the rank of a target number.

## 6. The new boundary estimate: order the two anchors

The low-total-rank exclusion is needed to obtain a reserve of insignificant factors. The previous dyadic sum incurred a factor D; it is avoided by ordering both intersecting labels, an idea in [Denis, BOUNDED_RANK](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/density_and_gluing_2026_11_26/BOUNDED_RANK.md). We give the growing-rank version here.

For a fixed h,p consider anchors of significant rank <=r=O_delta(log ell), d<=N^(2/3), d²/p<=N. Individual banks have sizes comparable to NV_U/d. For intersections of quotient length H'=N/[d,d']>=U, the usual gcd sum bounds their total by O(2^r e^mu(S) NV_U sum_d 1/d). In a shorter intersection write d=p u,d'=p v,T0=sqrt(N/p); u,v<=T0. A nontrivial gcd(u,v) is >U and H'=T0² gcd(u,v)/(uv)>=gcd(u,v), impossible. Thus gcd(u,v)=1. Count unordered short pairs by u<=v, and double. For fixed u their v lie in [u,T0] and, if the class is nonempty, v>=T0/U>=M^(1/13) for large M, since N>=sqrt M, p<=N^(2/3), and U=M^o(1).

Select the largest prime of v, which is >=M^(1/(13r)), and fix the complementary product. Chebyshev, applied on dyadic subintervals of [u/f,T0/f] above the lower cutoff, bounds its reciprocal prime sum by O(r(1+log(T0/u))/L). Summing reciprocal complements costs <=e^mu(S). Thus
\[
 \sum_{\substack{v\in[u,T_0]\\\text{short pairs}}}\frac1v
 \ll \frac{r e^{\mu(S)}}{L}(1+\log(T_0/u)).
\]
But H'=T0²/(uv)>=T0/u, so log(2H')>=log(2T0/u). Using the upper sieve (3), the sum of short intersection sizes at fixed smaller u is at most
\[
 \frac{C(N/d)}{\log(2T_0/u)}
      \frac{r e^{\mu(S)}}{L}(1+\log(T_0/u))
 \ll (N/d)\frac{r e^{\mu(S)}}L.
\]
In particular, relative to NV_U/d, the factor is O(r e^mu(S) V/L)=o(1), using V/L=B^-3. There is no factor log log M. Summing over the smaller anchors gives the full second moment bounded by ell^{O_delta(1)} NV_U sum_d 1/d. The Cauchy and root-payment proof of (7) therefore works here with this factor, without requiring d²/p<=N/U^c0.

Now exclude overloaded retained rows with total r_U<=C1 log ell for any fixed C1. Balance significant factors in decreasing size order. Each nonsingleton block satisfies d²<=product times its smallest factor (consider last insertion), hence d<=N^(2/3); each block with largest root p satisfies d²/p<=N. If the saturated block is a singleton >N^(2/3), the other is saturated as well since the singleton costs <=1, and its product is <N^(1/3). Choose a saturated anchor of the required size. It has nonempty significant support and root cost >=kappa.

For fixed h,d, H=N/d>=M^(1/6). The possible canonical cofactors are U-rough, squarefree and have <=C1 log ell factors. At most sqrt H of them are <=sqrt H; for the others select their largest prime >=H^(1/(2 C1 log ell)), fix the complement and apply Chebyshev. The sum of reciprocal complements is bounded by (1+mu_all)^(C1 log ell+1). Thus their number is <=(H/L) exp(O_{C1}((log ell)^2)). Relative to HV_U this is <=B^-3+o(1). The ordered-intersection root comparison, with (8), kappa^-1=ell², and polynomial ell factor, gives o(n/ell) rows. Their full price is O_delta(ell), so the exclusion costs o(n).

Let u0 be the product of insignificant external factors. If u0<U^c0 there are fewer than c0 such factors, and r_S=O_delta(log ell) then forces low total rank. Therefore on surviving overloaded rows
\[
 \boxed{u_0\ge U^{c_0}.} \tag{9}
\]

## 7. Rare-factor separation

If two distinct E-primes are present, initialize the two balanced significant blocks with one each, then insert other significant factors in the smaller block. The d²/p invariant still holds (an initially larger block never enlarged is a singleton). Choose a saturated block. The other contains an omitted rare prime e, and the significant product is <=N/u0. Thus (7) applies by (9). For fixed h,d, N/(de)>=u0>=U^c0, so summing the canonical cofactor counts gives b0<=C mu(E). Equations (5),(7),(8) and r=O_delta(log ell) make the number O_delta(n B^-1 ell^{O_delta(1)})=o(n/ell). Their full price is o(n). Thus at most one rare significant prime survives.

Exactly the same argument, using the omitted rare prime e, excludes for each fixed sigma>0 rows with e and a nonempty regular anchor d of load s_h+sum_{p|d}z_p>=1+sigma satisfying d²/p<=N/U^c0 for some root p|d. The exclusion costs o_delta,sigma(n) full price. Both rarity arguments use the actual penalty to show that source mass is negligible; they are not added as extra lower bounds to the final payment.

## 8. Shift the rare-profile boundary: no short forbidden quotient

The previous singleton payment used a cutoff N^(1/3) and needed a sparse-extra-sieve estimate even for short quotients. This is precisely where a second D factor entered. Change the cutoff to
\[
 K_h=(N/U^2)^{1/3}. \tag{10}
\]
Now every forbidden prime r in a bank below is <=H/U, with H the bank's quotient length. No short forbidden quotient occurs. For H>=H_* and any set of forbidden primes of mass o(1), each <=H/U and not dividing the divided divisor, (3) and a union bound give at least
\[
 (1-o(1))HV_U
\]
integers avoiding <=U and these primes: the count removed at r is at most C HV_U/r since H/r>=U. The source multiplicity is bounded above by the canonical U-rough count, with no extra forbiddances. This is all the relative transfer needed.

Fix the exact unsaturated profile h, and split rare primes into small e<=K_h and large e>K_h. Define Y0 by dropping the large rare contributions from Y (using this profile-dependent cutoff), Delta=F(Y)-F(Y0). On the target classify by first (smallest) small rare prime e dividing it, or e=1 if none, and define s'=s_h+z_e or s_h respectively. Split F(Y0) further into the disjoint expanded saturated (s'>=1) and unsaturated (s'<1) profiles. The three actual penalty resources sum to P_unsat(Y).

**Large rare class.** On a source row containing rare e and regular product d with largest prime p1, its core plus regular load exceeds 1+delta/2. The exclusion in §7 implies d/p1>e apart from o_delta(n) full price, since if d/p1<=e then d²/p1<=ed<=N/u0. Hence e²p1<ed<=N/U^c0. If e>K_h, then e³>N/U²>=N/U^c0, so p1<e. Also e<sqrt N. The second maximum of the regular product is <=e, so (6) gives W=sum_{p|d}z_p<=1+epsilon_M (singletons directly). Thus source excess (Y-2)_+ <=(s_h+z_e-1)_++epsilon_M. Pay via h,e bank of quotient N/e>=sqrt N, no other exclusions, using (3) and actual source multiplicities. At any target with this h the sum of its large rare charges (z_e-(1-s_h))_+ is <=Delta: for nonnegative t_i and c>=0, sum (t_i-c)_+ <=(sum t_i-c)_+, and F(u+v)-F(u)=(v-(1-u)_+)_+ with Y0>=s_h. Thus this class is paid only by Delta, to o(n) error.

**Small rare, expanded saturated.** For e<=K_h and s'>=1, put N_e=N/e and T_e=max(eU,P0). By (10), eU<=sqrt(N_e), and P0<=sqrt(N_e) for large M, so T_e<=sqrt(N_e). Compare the h,e bank and h,e,p banks for regular primes p<=N_e/T_e, requiring no smaller small rare prime (to ensure the first-rare profile). Their quotients H>=T_e, and every forbidden prime is <=e<=H/U. All H>=P0>=H_*. The comparison at the beginning of §8 applies. At most one source regular prime exceeds N_e/T_e and costs <=1. The excess is therefore paid by s'-1 plus the included regular prime weights. On the target this sum is <=F(Y0) on the corresponding first-rare profile, and each regular prime contributes only once per target. Total source charge is O(n): by (6) deletion of second largest bounds W<=2+epsilon_M, even if many factors; hence Y<=4+epsilon_M. Relative errors cost o(n). Different first-rare profiles are disjoint.

**Expanded unsaturated, including no rare.** There are at least two regular primes q1>q2>... if Y>2+delta/2 and s'<1. Deleting the second largest leaves W-z_q2<=1+epsilon_M by (6), since the new second maximum is <=q2 (singleton remainder immediate). Pay (s'+z_q2-1)_+ using the label (h,e,q2), with e=1 when absent. The actual source multiplicity includes all omitted cofactors. Quotient H=N/(e q2)>=sqrt(N/e). If e>1, H>=eU by (10), and all forbidden earlier small rare primes are <=e. If e=1, H>=sqrt N and K_h U=N^(1/3)U^(1/3)<=sqrt N since U<=sqrt N, so all small rare primes are <=H/U. In either case H>=P0>=H_*. Compare target capacities by the new union-bound criterion. On the target first-rare profile,
\[
 \sum_{q\text{ regular},q|b}(s'+z_q-1)_+
 \le F(Y_0(b)).
\]
This is the same pointwise superadditivity with c=1-s'>0. Thus all label charges simultaneously fit the actual hinge on this disjoint profile. No comparison of arbitrary stopping banks was used.

Combining these three disjoint resources proves sum of surviving overloaded source (Y-2)_+ <=P_unsat(Y)+o_delta(n). Restore the o_delta(n) price exceptions, use Z-Y=o_delta(1) on surviving rows and excess <=delta on nonoverloaded unsaturated rows. Since P_unsat(Y)<=P_unsat(Z), add (4) to get Phi_A(Z)<=2n+delta n+o_delta(n). First M→infinity at fixed delta, then delta→0, and apply the exact cap. This proves (1).

## 9. Positive-density fixed-gap reduction: eliminate diffuse light prices

Here fix rho>=rho0>0 and assume rho<=1/2, and suppose a sequence of original witnesses has Phi_A(X)>=(2+epsilon)n with epsilon>0 fixed. Use the capped Z, which has at least the same gap. By §2 it has bounded mean mu and a uniform exponential moment.

Choose beta>0 sufficiently small depending only on rho0,epsilon. Divide Z into the light part Q (bases with z_p<=beta) and heavy part H (other bases). We claim there is a deterministic constant C_M>=0 with
\[
 \frac1M\sum_{v\in J}|Q(v)-C_M|
 +\frac1M\sum_{v\in I}|Q(v)-C_M|
 \ll\sqrt\beta+o(1). \tag{11}
\]
Here is a shift-uniform proof, with no assumption about correlations of large primes. For p>M^(1/8), the mean light load on each interval is <=sum_{p>M^(1/8)} beta/(p-1)+pi(M)/M=O(beta)+o(1), by Mertens and the per-base total increment <=1. For p<=M^(1/8) truncate each light capped valuation at the largest level j with p^j<=M^(1/8). The expected loss per base is <=1/p^(j+1)+1/M, so the total loss is <=pi(M^(1/8))/M^(1/8)+pi(M^(1/8))/M=o(1). Let C_M be the sum of the reciprocal model means of the truncated light contributions. Their actual means differ from model by O(pi(M^(1/8))/M), uniformly. Diagonal second moments are bounded by the model moments plus the same error (use increments of squared capped weight); the model second moment at p is <=z_p² sum_{j>=1}(2j-1)/p^j <=C beta z_p/p. The sum is O(beta) since sum z_p/p<=mu. For distinct p,q, all retained-level divisibility counts differ from reciprocal product means by <=1/M. Summing positive increments (total <=1 per base) gives total cross-moment error O(pi(M^(1/8))²/M)=o(1). Subtract the squared mean (bounded uniformly by §2) to obtain variance O(beta)+o(1). Cauchy yields (11), adding back the discarded nonnegative light components.

The hinge is 1-Lipschitz. Hence replacing Q by C_M changes Phi by at most O(M sqrt beta)+o(M). Choose beta so small that this is <=epsilon n/2 for large M. The shifted load C_M+H still satisfies Phi_A(C_M+H)>=(2+epsilon/2)n. If C_M>=1, the hinge is linear everywhere and level domination for H gives Phi<=C_M n-(C_M-1)M<=n, contradiction. Thus C_M<1.

For d=1-C_M>0 there is an exact identity
\[
 \Phi_A(C_M+H)=C_M n+d\,\Phi_A(H/d).
\]
It implies Phi_A(H/d)>=(2+epsilon/2)n since the ratio of the gap only increases. Cap each heavy base again, by the general monotone-base cap in §1. The resulting load is the capped valuation load with prices
\[
 \widehat z_p=\begin{cases}0,&z_p\le\beta,\\
                 \min(z_p/d,1),&z_p>\beta.\end{cases}
\]
Its Phi is no smaller. This gives the following fixed-gap reduction:
\[
 \boxed{\text{A positive-density fixed-gap counterexample yields one with }
        \widehat z_p\in\{0\}\cup[\beta,1].} \tag{12}
\]
The prices after the operation are a new vector, not a claimed property of all old optimal vectors. The auxiliary capped load need not be the uncapped LP objective, but it suffices for a proof via cap domination; the corresponding uncapped vector is not asserted to retain the gap. Apply §2 to the new capped witness. Since its reciprocal weighted mean is bounded and the first price at every active base is >=beta, sum_{active p}1/p<=8/beta. Its number of active bases on a canonical row has a uniformly bounded exponential moment (expand exp of that count in nonnegative divisor increments). This is bounded independently of M or of a chosen small-prime cutoff. It does not bound the total rough rank, nor imply dispersion of the optimal prices.

## 10. Dense fixed-gap inverse bound using the second-largest prime

For the new capped witness, or indeed any capped positive witness with rho>=rho0, let U=M^c for a sufficiently small FIXED c>0. Write W(a)=sum_{p>U,p|a}z_p on canonical externally squarefree rows. Discard h>sqrt M (total price <=O(M(1+1/c)e^(-1/(2c))) by §2 and the h moment in §3), and external squares (price o_c(M) by §2). For the remaining profiles the standard fundamental lemma gives rough count (1+O(e^(-1/(16c)))+o_c(1))HV_U uniformly at H>=M^(1/8): use level M^(1/16), s=1/(16c). For saturated h, compare the profile count and external p<=N/M^(1/8) counts as in (4), dropping at most one prime. All these banks have H>=M^(1/8). Their relative errors times total source price O_{rho0}(n) tend to zero as c→0 after M→infinity.

For unsaturated h with r>=2 priced external factors q1>q2>..., the following elementary estimate needs NO group theorem:
\[
 (s_h+W-2)_+\le(s_h+z_{q_2}-1)_+ +(W-z_{q_2}-1)_+. \tag{13}
\]
For r<2 the overload is zero. Pay the first term through singleton h,q2 bank: since q1 q2<=N, quotient H=N/q2>=sqrt N>=M^(1/4). No rare bans are necessary. For each label count actual source multiplicity. On the target exact h the sum of label charges is <=F(Z) by superadditivity with deficit 1-s_h>=0; no duplicate base is credited. Across h the banks are disjoint; saturation used only saturated profiles. Therefore
\[
 \boxed{\Phi_A(Z)\le2n+
 \sum_{\substack{a\in A\text{ retained}\\s_h<1,\ r\ge2}}
               (W(a)-z_{q_2(a)}-1)_+
       +E_{\rho_0}(c)n+o_c(n),} \tag{14}
\]
where E_{rho0}(c)→0 as c→0. The explicit errors above suffice, and the count of labels does not multiply the relative error because actual source multiplicities are summed. This is a global penalty comparison, not a short-bank assertion.

On a canonical row W-z_q2-1<=sum_{j>=3}z_qj because z_q1<=1. Every q_j for j>=3 is <=M^(1/3) by the product constraint. In particular (14) gives
\[
 \boxed{\Phi_A(Z)\le2n+
   M\sum_{M^c<p\le M^{1/3}}\frac{z_p}{p}
   +E_{\rho_0}(c)n+o_c(n).} \tag{15}
\]
For fixed rho0,epsilon choose c>0 sufficiently small and then M large, so the error is <=epsilon n/8. Applying to the new witness (12), of gap >=epsilon/2, forces intermediate mass at least (epsilon/4)rho. This rules out witnesses whose macroscopic price mass is confined to exponent >1/3 plus an arbitrarily small-exponent core. More precisely, by (14) the residual sum must be >=epsilon n/4, on rows with >=3 distinct priced external factors. The exponential moment of their priced rank from (12) allows discarding its tail r>R at cost <=epsilon n/8 for some fixed R depending on beta,rho0,epsilon: its expected r 1_{r>R} tends to zero uniformly; the residual is <=r. Thus a positive fraction of the source consists of retained rows with 3<=r<=R, each having at least three such factors, and the sum of their residuals is >=epsilon n/8. This is a necessary condition for a fixed-gap counterexample in the capped model; it includes arbitrary omitted low/zero-price cofactors.

What is not proved is a bound for the remaining residual in (14). In particular the finite priced rank does not justify the independent bounded TOTAL rough-rank cover, since arbitrary unpriced factors occur. Nor does positivity force the second-maximum regular-price constraint at fixed density: the previous report's centered counterexample already disproves that claim. The reduction (12)–(15) uses the fixed gap and does not revive that assertion.

## 11. Integer covering and complete density bookkeeping

For the new near-dense theorem (1), n>=M/(log M)^2. The slack LP and large-prime restoration of [second-maximum payment, §8](erdos708-second-maximum-payment.md) apply: peel rows containing p>4n (unique, exponent one), and if the remainder n0 has positive limiting proportion, apply the dual bound with original M and t0=t+O(1). To handle the upper endpoint t0>2D, use the preceding capped-atom theorem since then t0/(log D)^2→infinity and t0<=.30L. If n0=o(n), use the known uniform linear bound for the remainder. At most pi(4n)=o(n) fractional positions in the unit-slack LP can be rounded up, and remaining integer deficits are repaired within the paid slacks. Restore each peeled row p h' by a fresh multiple of h' (at least p>4n choices) and, if needed, a fresh multiple of p by full level capacity. The restoration costs at most two per row. Thus (1) also gives tau<=2n+o(n).

For sequences with t→infinity, use the following exhaustive split (or pass to subsequences):
* t<=D: theorem (1).
* D<t<=L/4: preceding capped-atom theorem, since D/(log D)^2→infinity.
* t>L/4: n<M^.75<M^.8201, hence within the independent [TRIPLE_TRANSFER](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/sparse_threshold_2026_11_26/TRIPLE_TRANSFER.md) theorem as stated in its [STATUS](https://github.com/DenisUkranian/erdos-708-research/blob/main/STATUS.md). This is conditional on that proof, not independently audited.

The last theorem is for H (level cover); H>=tau and weak duality gives Phi_A(X)<=tau, since for every ordinary cover C, sum_A X<=sum_C X and sum_C X-P_I(X)<=sum_C min(X,1)<=|C|. Thus no converse LP-to-level implication is used. Together these results cover every vanishing density, **conditional on the cited preceding sparse/intermediate proofs**, with no lower speed restriction. The split includes arbitrarily oscillating sequences tending to vanishing density by taking subsequences. For rho with a positive limit, the independent [DENSITY_THRESHOLD](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/density_and_gluing_2026_11_26/DENSITY_THRESHOLD.md) states the ordinary cover <=2n for rho>=.3920; we read the proof structure but did not replay its large certificate. A sequence with limit .3920 from below does not automatically belong to its stated range.

Accordingly the remaining issue is the positive-density case (a fixed positive limit <=.3920, including approach to that endpoint from below). If the dual inequality were established uniformly on each compact subset of positive density below the known range, vertex rounding would cost pi(M)=o(n), so no additional integer obstruction at positive density would remain. This is a conditional implication, not completion of stage four or five. No universal g(n) claim is made.

## 12. Verification and scientific status

Wolfram checks of the mean-bound algebra, positive-part inequality, ordered-boundary denominator, changed rare cutoff geometry, and constant-offset normalization returned True (seven tests). The Resolve run emitted replacement-limit warnings for a Max expression, so the raw warning is recorded, not concealed; the elementary positive-part inequalities are proved directly in the text and are not based on the symbolic solver. The check is not a certificate of sieve estimates or the asymptotic chain. Code and raw output are in ../../code/wolfram/verify_708_slow_density.wl and ../../results/slow_density_output.txt.

| Result | Status |
|---|---|
| Uniform moment bound (2) | Direct analytic proof; related entropy idea already in Denis |
| Slow-deficit theorem (1) | Written analytic proof with standard sieve |
| Near-dense integer covering | Derived by LP rounding and restoration |
| All vanishing densities | Conditional synthesis with previous and independent sparse proof |
| Dense price-floor reduction (12), inverse bound (14)–(15) | Direct analytic proofs |
| Elimination of dense residual, universal dual and universal integer theorem | OPEN |

The new ordered intersection estimate adapts the independent bounded-rank idea to the growing significant rank. The reserve in (10) removes the separate short-forbidden-quotient problem; this is not the previously refuted relative comparison. No g(9),g(10) enumeration, no modifications to Denis's repository, no independent full-chain audit, no Lean formalization, and no claim of literature priority.
