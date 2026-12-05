# Significant-rank compression and separation of rare factors

30 November 2026. **Partial analytic result, conditional on explicitly identified earlier theorems. The third stage is still open.** The new reduction eliminates all overloaded unsaturated source rows with two or more rare significant factors, reduces the effective rank to iterated logarithms, and makes the total unsaturated hinge O(n). It does not establish a vanishing root deficit for the surviving classes.

## 1. Setup and dependencies

Let J=[1,M], I=(x,x+M] with x>=0 an arbitrary integer, A subset J, |A|=n, and M/L^{K2}<=n<=M/L^{K1} for fixed 0<K1<=K2, L=log M, D=log L, ell=log D. Let
\[
 U=\exp(L/(D^2\ell)),\quad \kappa=\ell^{-2},\quad
 X(a)=\sum_{p\le M}z_pv_p(a),\quad 0\le z_p\le1,
\]
\[
 P=P_I(X)=\sum_{b\in I}(X(b)-1)_+,\qquad
 \Phi_A=\sum_A X-P\ge0.
\]
All error estimates are uniform in A, prices and x (with fixed density exponents and fixed overload margin). We use four earlier inputs, not claimed to have been independently re-proved in this run:

1. The moment bound P=O_{K2}(nD) and negligible total source weight of external squares p²|a, p>U, from [mixed-anchor-compensation](erdos708-mixed-anchor-compensation.md), §2.
2. Its Theorem 4, (6.1): for every fixed delta>0, overloaded rows X>2+delta and r_U>=C_delta ell have total source weight o(n).
3. The saturated-profile theorem (18), and the exceptional-prime/pool decomposition (3)-(4), from [logarithmic-template-transfer](erdos708-logarithmic-template-transfer.md): exact profile h=product_{p<=U}p^{v_p(a)}, s_h=X(h); S={p>U:z_p>kappa}; rare E subset S with mu(E)=O(D^{-4}ell^4); regular G=S\E. In particular mu(S)=O(log ell), exp(mu(S))=O(ell²) as in [rooted-short-bank-transfer](erdos708-rooted-short-bank-transfer.md), (1). Here mu(F)=sum_{p in F}1/p.
4. The second-maximum group inequality (9) and the root-deficit inequality (8) of [rooted-short-bank-transfer](erdos708-rooted-short-bank-transfer.md).

We use the actual target hinge split by the exact U-profile: P_sat for s_h>=1, P_unsat for s_h<1. The earlier theorem (18) states
\[
 \sum_{a:s_h\ge1}X(a)-P_{\rm sat}\le2|A_{\rm sat}|+o(n). \tag{1}
\]
Thus
\[
 P_{\rm unsat}\le \sum_{a:s_h<1}X(a)+2|A_{\rm sat}|+o(n). \tag{2}
\]
On unsaturated rows with X<=3 the load is bounded; on the remaining rows the preceding large-rank theorem with margin 1 leaves r_U=O(ell), apart from total load o(n). Since s_h<1 and external squares cost o(n), (2) yields
\[
 \boxed{P_{\rm unsat}=O(n\ell).} \tag{3}
\]
The improved budget is for **all positive witnesses**, not just witnesses of a fixed gap. No global bound P=O(nell) is asserted.

We may also disregard source h>M^{1/sqrt D} at total weight o(n). Indeed for theta=1/log U, the positive Euler product bound is
\[
 \sum_{h>M^{1/\sqrt D},\,P^+(h)\le U}1/h
 \le \exp(-D^{3/2}\ell+O(D)).
\]
Multiplying by M and the trivial price bound L/log2 proves the claim. Set N=M/h; for retained profiles N>=M^{1-1/sqrt D}. For the remainder fix 0<delta<=1 and work on unsaturated, externally squarefree, moderate-profile rows X>2+delta with r_U<=C_delta ell. Their complement among overloaded unsaturated rows has weight o_delta(n) by the preceding inputs. Write
\[
 x_a=s_h+\sum_{p\mid a,\,p\in S}z_p,\qquad
 0\le X(a)-x_a\le\kappa C_\delta\ell=o(1). \tag{4}
\]

## 2. A constant-factor sieve and a rooted family inequality

We do not seek the false relative comparison of arbitrary short stopping banks. We only need the usual lower sieve for an interval whose length is a sufficiently large fixed power of U. Put V_U=product_{p<=U}(1-1/p). There exists an absolute integer c0>=4 such that uniformly for arbitrary real half-open positive intervals K of length H,
\[
 R_U(K)\gg HV_U\quad(H\ge U^{c_0}),\qquad
 R_U(K)\ll H/\log(2\min(U,H))\quad(H\ge1). \tag{5}
\]
The upper bound is the Selberg argument of the earlier reports. For the lower bound apply the dimension-one fundamental lemma (e.g. T. Tao, 254A Notes 4, Lemma 17, https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/). For divisibility by squarefree d the main term is H/d with remainder at most 1. The dimension condition follows from Mertens, with g(p)=1/p. Take a fixed sufficiently large s so that the relative main-term error O(e^{-s}) is less than 1/2, and sieve level U^s; the combinatorial weights have absolute value <=1. The remainder is O(U^s)=o(HV_U) if c0>=s+2. This establishes (5), including arbitrary shifts. We also use the ordinary Chebyshev upper estimate pi(T)<<T/log T. No lower bound on arbitrary small conditional windows is used.

Let F be a set of significant primes (>U), each having z_p>=beta>0. For each selected source row assign one nonempty squarefree anchor d, supported on F, dividing a/h, and a root p|d with
\[
 s_h+\sum_{q\mid d}z_q\ge1+\sigma,\quad
 \omega(d)\le r,\quad d^2/p\le N/U^{c_0}. \tag{6}
\]
Fix a pair (h,p); all distinct assigned anchors constitute a family. For each such d let C_d={b in I:h(b)=h,d|b}. Its cardinality is R_U(I/(hd)), hence between fixed constant multiples of NV_U/d by (5). Two anchors d,e with the same root have [d,e]<=de/p<=N/U^{c0}, and thus
\[
 |C_d\cap C_e|\ll NV_U/[d,e].
\]
For each d, sum over gcd(d,e) and the complementary squarefree factors of e. This gives
\[
 \sum_e 1/[d,e]\le (2^r/d)\prod_{q\in F}(1+1/q)
 \le 2^r e^{\mu(F)}/d.
\]
Writing T_{h,p}=NV_U sum_d 1/d, Cauchy-Schwarz applied to the bank multiplicities proves
\[
 |\bigcup_d C_d|\gg T_{h,p}/(2^r e^{\mu(F)}). \tag{7}
\]
For all h,p, the unions need not be mutually disjoint. However on each target b in them there is only one h, and each root p dividing b is credited once with z_p. Every credited point has X(b)>=1+sigma, so the sum of credits is at most X(b)<=(1+sigma) (X(b)-1)_+/sigma. Since h is unsaturated, summing gives the **single-budget inequality**
\[
 \frac{1+\sigma}{\sigma}P_{\rm unsat}
 \ \ge\ \sum_{h,p}z_p|\bigcup_d C_d|. \tag{8}
\]
In particular if source multiplicity per anchor is at most B NV_U/d, (7)-(8) give, for the set T of assigned rows,
\[
 |T|\ll_\sigma P_{\rm unsat}\,\beta^{-1}2^r e^{\mu(F)} B. \tag{9}
\]
Here B can be any uniform upper bound on actual conditional demand. The argument is about the count of source rows, not just the reciprocal mass of the support. All target roots and target valuations may be arbitrarily numerous.

## 3. Significant-rank compression

**Theorem 1.** With the hypotheses in §1 there is a fixed C'_delta such that
\[
 \sum_{\substack{a\in A:s_h<1,\ X(a)>2+\delta\\
             \#\{p\in S:p\mid a\}\ge C'_\delta\log\ell}}
 X(a)=o_\delta(n). \tag{10}
\]

Proof. Work on the retained rows of §1. In each dyadic strip m<=r_S(a)<2m, m>=C'_\delta log ell, discard floor(eta r_S) lowest-price significant primes, eta=delta/64. Their price is at most eta x_a. By (4), for sufficiently large M the retained load, including h, is >2+delta/2; e.g. (1-delta/64)(X-delta/8)>2+delta/2 for X>2+delta. Let V be the product of the remaining significant primes.

Partition these factors into two blocks by assigning each next prime to the smaller current product. If d is either block and p its largest prime, d²/p<=V (the final larger block was no larger than the other just before its last insertion). The sum of the two loads including h is at least the retained load, so one block has load >1+delta/4. It is nonempty since s_h<1. Assign it as anchor, p as root. At least k+1 discarded S-primes are outside d, k=floor(eta m/2); for large M k>=c0. Thus V<=N/U^{k+1}, so (6) holds.

For each d, choose k of the discarded primes, whose product is v. One more discarded prime guarantees N/(dv)>=U. The exact profile implies that the remaining quotient is U-rough, so by (5) the number of rows for this v is <=C NV_U/(dv). Summing over unordered k-subsets gives B<=C mu(S)^k/k!. In (9) take beta=kappa, r<=2m, F=S. The reciprocal of the combined demand/congestion factor is at least
\[
 G_m=2^{-2m}e^{-\mu(S)}\,k!/\mu(S)^k .
\]
If mu(S)=0 the strip is empty. Otherwise mu(S)<=C log ell and k>=eta m/3 for large M. Using k!>=(k/e)^k,
\[
 \log G_m\ge k\log(k/(e\mu(S)))-2m\log2-\mu(S).
\]
Choose C'_delta large enough (depending only on delta and the fixed mass constant) that this is >=12 log ell whenever m>=C'_delta log ell. The choice is possible since k/(e mu(S))>=eta C'_delta/(3eC) and k grows linearly in m. Thus (3),(9) bound each strip by O_delta(n ell^{-9}) rows. There are O(log ell) strips (r_S<=C_delta ell). Multiplying by the per-row load O_delta(ell), summing, and restoring the discarded exceptional rows proves (10). □

The gain is obtained because the significant support has reciprocal mass O(log ell), not O(ell), while the budget of the unsaturated hinge is (3). Crucially, the fixed-power lower sieve (5) avoids requiring a discarded product with at least 200 ell factors. This change is needed for rank compression to the smaller scale.

## 4. Low *total* rank exclusion using an aggregated boundary estimate

After (10), assume r_S<=R=C'_delta log ell. Let r_U denote the full external rank, including zero-price factors. A further theorem applies if r_U=O_delta(log ell), with any fixed coefficient in the O. Unlike §2, we need to allow intersections of short quotient banks. We only bound their aggregate, not their relative size.

**Lemma 2.** Suppose in a family at fixed h,p each anchor d is supported on S, has omega(d)<=R, contains p, and satisfies
\[
 d\le N^{2/3},\qquad d^2/p\le N .
\]
Then (7) still holds, up to a factor polynomial in ell (with exponent depending on the fixed rank coefficient). More precisely the second-moment bound is
\[
 \sum_{d,e}|C_d\cap C_e|\ll_\delta \ell^{C''_\delta}\,NV_U\sum_d1/d. \tag{11}
\]

Proof. Each individual bank has quotient length >=N^{1/3}>=M^{1/4} for large M, so (5) applies on both sides. Write d=p u,e=p v,T=(N/p)^{1/2}; u,v<=T. Their intersection quotient is T²/[u,v]>=1. For lengths >=U the preceding gcd argument gives sum per fixed d at most C(NV_U/d) 2^R exp(mu(S)), a polynomial in ell. If the length is <U then gcd(u,v)=1, since otherwise T²/[u,v]>=gcd(u,v)>U. For the short contribution H'=T²/(uv), group by 2^j<=H'<2^{j+1}, 0<=j<=log_2 U. Since p<=N^{2/3}, T>=N^{1/6} and v>=T/U>=M^{1/10} for large M. For a dyadic multiplicative interval of such v, its reciprocal mass is
\[
 \sum_v1/v\ll (R/L)e^{\mu(S)}. \tag{12}
\]
Indeed select a largest prime q of v, at least M^{1/(10R)}, and fix f=v/q. The permitted primes q lie in one multiplicative interval of ratio at most 2 with this lower cutoff; Chebyshev and partial summation give reciprocal mass O(R/L). The sum of 1/f over squarefree S-products is <=exp(mu(S)). The upper bound counts all possibilities, including ties, so no uniqueness assumptions are needed.

By (5), the contribution of this band per d is at most
\[
 C(N/d)\sum_v\frac{1}{v\log(2H')}
 \ll (N/d)\frac{R e^{\mu(S)}}{L(1+j)}.
\]
Summing j and dividing by NV_U/d costs O((log U/L) R e^{mu(S)} D), which is at most polynomial in ell (indeed it tends to zero for R=O(log ell)). This proves (11). Cauchy-Schwarz yields the stated union lower bound. □

**Theorem 3.** For any fixed C>0 the overloaded unsaturated rows with r_U<=C log ell have total full load o_delta(n).

Proof. Apply the earlier exclusions in §1 and choose balanced blocks of the significant factors, now inserting in **decreasing size order**. The invariant d²/p<=V<=N holds with largest root p; moreover any nonsingleton final block has d²<=V q where q is its smallest prime: for the final larger block use its last insertion, and for the smaller block d²<=V. Since q<=sqrt d, d<=N^{2/3}. There is a block of load >1+delta/4 by (4). If the chosen saturated block is a singleton p>N^{2/3}, the other block is saturated too, because deleting a price <=1 from x_a>2+delta/2 leaves >1+delta/2. Choose the other block, which is nonempty and has product <=N/p<N^{1/3}. Hence the selected anchor always satisfies Lemma 2.

For fixed h,d, the quotient of a/(hd) is at most H=N/d>=M^{1/4}, squarefree and supported on primes >U, with at most C log ell factors. Its number of possible values is at most
\[
 (H/L)\exp(O_{C}((\log\ell)^2)). \tag{13}
\]
Proof: integers <=sqrt H cost sqrt H. In each larger integer select its largest prime >=H^{1/(2C log ell)} and fix the complementary product f. Chebyshev bounds the number of possible primes by O_C((log ell)H/(f L)); the sum of 1/f for at most C log ell distinct primes >U is <=sum_{j<=C log ell} mu_all^j/j!, where mu_all=sum_{U<p<=M}1/p=O(ell). The latter is exp(O_C((log ell)^2)). The empty product is allowed. This is a count of **all** source cofactors, not merely significant ones.

Relative to NV_U/d, (13) costs B<=D^{-2+o(1)} because V_U is comparable to 1/log U and log U/L=1/(D²ell). Use Lemma 2, the root-weight payment (8), and beta=kappa. This gives at most O_delta(n ell^{C''+3} D^{-2+o(1)}) assigned rows by (3), with polynomial exponent fixed. Their full load per row is O_delta(ell); the total is o(n). □

This proof borrows the boundary aggregation idea from Denis's [PRUNED_RESERVE](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/density_and_gluing_2026_11_26/PRUNED_RESERVE.md) and balanced blocks from the preceding mixed-anchor paper, but the rank-dependent estimates are explicit here: at rank O(log ell), the truncated reciprocal sums are D^{o(1)}. No use of a fixed-rank result with an unverified growing constant is made.

## 5. Two rare factors cannot coexist on a linear overloaded unsaturated source

Retain the exclusions of §§1,3,4. Put
\[
 u_0(a)=\prod_{p>U,\ p\mid a,\ p\notin S}p.
\]
If u_0<U^{c0}, then there are fewer than c0 such factors, so r_U<=R+c0=O_delta(log ell). Theorem 3 eliminates these rows with full weight o(n). We may consequently impose u_0>=U^{c0} on all remaining overloaded unsaturated rows. No source density or probability assumption about the low-price factors is made.

**Theorem 4 (separation of rare factors).**
\[
 \boxed{\sum_{\substack{a\in A:s_h<1,\ X(a)>2+\delta\\
                       \#\{p\in E:p\mid a\}\ge2}} X(a)
              =o_\delta(n).} \tag{14}
\]
Proof. Select two distinct rare factors e1,e2 of the row. Initialize two blocks with e1,e2 separately, then put all other S-primes successively into the smaller current product. The invariant d_i²/p_i<=V, p_i the largest prime of the block, holds as before: a final larger block that never received an additional prime is a singleton and satisfies the invariant trivially; otherwise use its last insertion. The two rare factors remain in distinct blocks. Here V is the product of all S-factors, V<=N/u_0<=N/U^{c0}. Since x_a>2+delta/2, select one block of load >1+delta/4. It is nonempty; it satisfies (6), and the other block contains a rare prime e not in d.

For fixed h,d, every assigned row has such an omitted e and contains the full low-price product u_0 disjoint from both d and e. Thus N/(de)>=U^{c0}. The number of rows with a given omitted e is <=C NV_U/(de) by (5) and exact h. Summing over all e in E not dividing d with N/(de)>=U^{c0} gives
\[
 B\le C\mu(E)=O(D^{-4}\ell^4).
\]
Notice that this bounds conditional multiplicities uniformly in h,d; it is not a claim that the rare support has small unconditional source weight. Apply (9) with r=R, beta=kappa and F=S. By (3), 2^R exp(mu(S))=ell^{O_delta(1)} and hence the number of assigned rows is O_delta(n D^{-4}ell^{O_delta(1)}). Their per-row load is O_delta(ell); the full weight is o(n). Restoring earlier exclusions proves (14). □

The following stronger usable form follows from the very same argument, with no additional payment of the hinge.

**Theorem 5 (one rare factor with a balanced saturated complement).** Fix sigma>0. The total weight of retained overloaded unsaturated rows that contain a rare prime e and possess a nonempty squarefree regular-prime anchor d|a/h and root p|d such that
\[
 s_h+\sum_{q|d}z_q\ge1+\sigma,\qquad
 d^2/p\le N/U^{c_0}
\]
is o_{delta,sigma}(n). Indeed e is outside d, the low-price product ensures N/(de)>=U^{c0}, and the conditional multiplicity bound and (9) are identical to those in Theorem 4. This includes a regular singleton p with s_h+z_p>=1+sigma, since p<=N/u_0. It also includes the whole regular part d if d²/maxprime(d)<=N/U^{c0}. Therefore, except for o(n) full weight, a surviving row containing a rare prime has no such saturated regular anchor. The proof spends the full unsaturated hinge only to infer rarity of a class; it does not add this lower bound to another lower bound for the same hinge.

## 6. Consequences of the second-maximum inequality

On each retained overloaded unsaturated row there is now at most one rare significant prime. Write e_a for its price, zero if absent; write V_reg(a) for the regular load. If there are at least two regular primes, let q1>=q2 be their two largest by numerical size. The second-maximum inequality (9) from rooted-short-bank-transfer gives
\[
 V_{\rm reg}(a)\le1+\min(z_{q_1},z_{q_2})+o(1). \tag{15}
\]
Indeed delete either q1 or q2; the second largest of the remaining set is no larger than the removed prime, hence the product of the remaining set times its second maximum is <=a<=M. A singleton remainder is bounded directly by 1. If there are fewer than two regular primes the regular load is <=1. Thus X<=4+o(1) on the remaining rows, by (4), s_h<1 and e_a<=1. The eliminated overloaded rows contribute o(n) full weight, and nonoverloaded rows have bounded X. Equation (2) now improves to
\[
 \boxed{P_{\rm unsat}=O_{K_1,K_2}(n).} \tag{16}
\]
For this conclusion we may fix delta=1 throughout the exclusions, so no delta-dependent density threshold is being varied.

For any fixed delta>0 a surviving overload with at least two regular factors must satisfy
\[
 s_h+e_a+\min(z_{q_1},z_{q_2})>1+\delta-o(1). \tag{17}
\]
If a rare prime is present, Theorem 5 further forces s_h+max_{q regular}z_q<=1+sigma outside an o_{delta,sigma}(n) weight exception, for each fixed sigma>0. In particular the surviving cases need genuine mixed interactions; a regular singleton with enough core load is insufficient for a counterexample.

These inequalities do not imply the vanishing of the bad-root mass. For example the abstract logarithmic size/price configuration
\[
 (a_p,z_p)=(.35,.6),(.35,.6),(.20,.2)\quad\text{(regular)};
 \qquad (.03,.8)\quad\text{(rare)},\quad s_h=.2
\]
has total log size .93 before h, total price 2.4, and respects every applicable second-maximum constraint on tuples of regular types, even repetitions. To check: two .35 factors and an extra second maximum .35 already exceed one; with one .35 factor and k factors .2 the budget permits at most two .2 factors, and price <=1; tuples entirely of .2 factors have length <=4. The regular singleton plus s_h does not saturate. This is a feasible abstract type configuration under these necessary conditions, not an arithmetic positive dual witness, nor a counterexample to the desired coefficient. It also avoids the previous double-deletion price criterion for the rare prime and a largest regular prime since .8+.6=1.4. The example warns against declaring (17) impossible from the group inequalities alone.

## 7. Further compression at any fixed number of iterated scales

A consequence of the linear budget (16) is that rank compression can be repeated at successively larger price thresholds. Let beta in [kappa,1) tend to zero and S_beta={p>U:z_p>beta}. The argument of the earlier high-price localization (Lemma 1 in logarithmic-template-transfer) with k=ceil(2/beta) implies
\[
 \mu(S_\beta)=O(1+\log(1/\beta)).
\]
In detail, primes up to M^{beta/4} in S_beta have reciprocal mass <=exp(-c K1 D beta), since k=O(ell²), k beta>=2 and (k+1)beta/4<=.7 for sufficiently small beta. The remaining mass is <=log(4/beta)+O(1) by Mertens. The high-price localization uses the global P=O(nD), which is still available even though the unsaturated budget is sharper.

On any class of unsaturated overloaded rows where dropping prices <=beta loses o(1) per row, the proof of Theorem 1 applies with S_beta, root cost beta, and P_unsat=O(n). In dyadic strips m<=r_beta<2m, take k=floor(eta m/2) as before. For a sufficiently large constant C_delta and m>=C_delta(1+log(1/beta)), one obtains
\[
 2^{-2m}e^{-\mu(S_\beta)}k!/\mu(S_\beta)^k
 \ge \exp(c_\delta m),\qquad
 \exp(c_\delta m)\ge\beta^{-6}\ \text{ at the first strip}.
\]
The constant may be chosen by the explicit Stirling inequality of §3. Summing dyadic strips with their individual exponential factors, rather than using the maximum old rank, gives o(n) full weight: on a strip X<=1+2m+o(1), and the weighted sum is
\[
 \ll_\delta n\beta^{-1}\sum_{j\ge0}(1+2^{j+1}m_0)
                    \exp(-c_\delta 2^j m_0)=o(n),
 \quad m_0=\lceil C_\delta(1+\log(1/\beta))\rceil .
\]
Thus outside o(n) weight, r_beta=O_delta(1+log(1/beta)).

For example, from r_S=O_delta(log ell) choose beta=(log ell)^{-2}; the additional neglected load is at most beta r_S=o(1), by (4) and (10). Then r_beta=O_delta(log log ell). Repeat at any fixed finite number of successive iterated-log scales, each time choosing the inverse square of the preceding rank scale; the accumulated loss is o(1) for a fixed number of iterations. This is not a proof of a uniformly bounded effective rank: a number of iterations growing with M would require new uniform error control. Neither the loss from discarding a fixed positive price threshold nor the terminal finite-scale rank is asserted to vanish.

## 8. Root-deficit consequence and unresolved global step

The previous rooted theorem defines a row integral E(a) by the weight of bad roots above one. Since 0<=E(a)<=x_a<=X(a), each negligible full-load class eliminated in §§3–5 contributes o(n) to that integral. The previous inequality (8) can therefore be sharpened to
\[
 \Phi_A(X)\le 2n+\delta n+
         \sum_{a\in \mathcal R_\delta} \mathcal E(a)+o_\delta(n),
\]
where R_delta consists of unsaturated overloaded squarefree rows with moderate h, r_U<=C_delta ell, r_S<=C'_delta log ell, u_0>=U^{c0}, at most one rare significant prime, and the restrictions (15)–(17). For a rare-containing row no balanced regular anchor with fixed excess sigma exists after excluding another o_{delta,sigma}(n) weight. The total unsaturated hinge obeys (16). One can additionally compress significant prices at any fixed number of iterated scales as in §7, if useful for a new transfer. When using Theorem 5 with a given sigma fix it before M tends to infinity; a uniform moving margin is not claimed.

This reduction is stronger than a local sieve improvement: (14) and the other exclusions are obtained by comparing whole rooted anchor families with the actual global unsaturated hinge. The root budget is not spent twice. However the remaining root integral is **not proved o(n)**. In particular, zero-rare configurations with core plus regular factors, and one-rare configurations without a balanced saturated regular complement, have not been shown to have a negligible integral. Neither the previous pointwise group constraint nor fixed-depth rank compression supplies this missing estimate. No claim is made that an equivalent optimal price vector with sparse support exists.

The full dual inequality for arbitrary prices, stage three, the conditional integer step of the earlier report, and the universal coefficient g(n)<=(2+o(1))n remain open. No new statement for other densities is made. The new proofs have not been independently reviewed or Lean-formalized. No g(9),g(10) enumeration was done. Denis's repository was used read-only; its [RESIDUAL_GAP](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/density_and_gluing_2026_11_26/RESIDUAL_GAP.md) uses sparse color reservation and fixed-rank removal, whereas here the unsaturated penalty split and the explicit growing-rank boundary estimate are essential. Literary priority is not claimed.

## 9. Computational check

Wolfram Language was used to check all two-type tuples of multiplicities 0..6 in §6 against their size-budget implication, the rational configuration's total price and size, the failure of the double-deletion price bound, and the real-algebraic pruning inequality used in §3. Actual output:
{True, 12/5, True, True, True}.
Code: ../../code/wolfram/verify_708_significant_rank.wl; output: ../../results/significant_rank_output.txt.
This is only a finite/rational/algebraic check, not a certificate for the analytic sieve or the asymptotic theorem.

| Result | Status |
|---|---|
| (3), unsaturated hinge budget O(n ell) | Proved using earlier saturation and rank theorems |
| Theorem 1, (10), significant-rank O(log ell) | Proved using explicitly cited earlier inputs and standard lower sieve |
| Lemma 2 and Theorem 3, growing-rank boundary aggregation | Analytic proof |
| Theorems 4–5, separation of rare factors | Analytic proof with the stated prior dependencies |
| (16), linear unsaturated budget | Consequence of the preceding proofs and earlier group constraint |
| §7, arbitrary fixed-depth compression | Proved; unbounded depth not controlled |
| Remaining root deficit o(n), equation (20), universal asymptotic | OPEN |


## 10. Addendum: uniform price-tail tightness and reduction to fixed significant rank

The fixed-depth observation in §7 can be strengthened: the number of compression iterations may grow with M if the errors are summed over their actual rank scales. This proves a finite significant-rank reduction for the full dual bound, not a bounded total rough-rank reduction.

### 10.1. Uniform counting lemma

Fix 0<delta<=1 and restrict to externally squarefree unsaturated source rows of full load X<=5 (all remaining overloaded rows have this property for sufficiently large M by §6). For beta in [kappa,1/10] write
\[
 S_\beta=\{p>U:z_p>\beta\},\quad
 x_\beta(a)=s_h+\sum_{p\mid a,p\in S_\beta}z_p,\quad
 r_\beta(a)=\#\{p\mid a,p\in S_\beta\}.
\]
There is a constant C_delta such that, uniformly over this whole interval of beta,
\[
 \#\{a:s_h<1,\ X(a)\le5,\ x_\beta(a)>2+\delta/2,\
      r_\beta(a)\ge\lceil C_\delta(1+\log(1/\beta))\rceil\}
 \ll_\delta n\beta^4. \tag{18}
\]
The count excludes external squares. The constants also depend on the fixed density exponents, which are suppressed.

Proof. The bound mu(S_beta)<=log(4/beta)+O(1) is uniform: in the proof of the earlier localization lemma use k=ceil(2/beta)<=2 ell²+1, with k beta>=2 and (k+1)beta/4<=0.55. Every error estimate there is uniform for such k: in particular k log k=o(D) and the exceptional reciprocal mass is bounded by exp(-cD/ell²), which tends to zero uniformly. The linear budget (16) is independent of beta.

Use the proof of §3 with eta=delta/128, sigma=delta/8, F=S_beta, root weight >=beta and dyadic strip m<=r_beta<2m. Removing floor(eta r_beta) least-priced significant factors leaves load >2+delta/4. Choose C_delta so large that for m>=m0=ceil(C_delta(1+log(1/beta))), k=floor(eta m/2) satisfies k+1>=c0, k>=eta m/3, and the Stirling estimate gives
\[
 2^{-2m}e^{-\mu(S_\beta)} k!/\mu(S_\beta)^k\ge e^m.
\]
The choice is uniform in beta because mu(S_beta)<=C(1+log(1/beta)). Enlarge C_delta so m0>=6 log(1/beta) and m0>=1. By (9), the number in a strip is <=C'_delta n beta^{-1} exp(-m), without an error that grows with the number of strips. Sum over m=2^j m0. The sum is O(e^{-m0})=O(beta^6), so the result is in fact O_delta(n beta^5), which implies (18). The proof requires no bound on the original full rough rank, and makes no assumption that beta tends to zero. □

### 10.2. Fixed significant-rank reduction

**Theorem 6.** Fix 0<delta<=1. For every sufficiently large fixed integer R (depending on delta and density constants), put beta_*=R^{-2}. Except for a set of overloaded unsaturated rows of total full price
\[
 O_\delta(nR^{-8})+o_\delta(n),
\]
every overloaded unsaturated row satisfies
\[
 r_{\beta_*}(a)\le R,\qquad
 0\le X(a)-x_{\beta_*}(a)\le3/R+o_\delta(1). \tag{19}
\]
As elsewhere external squares are included in the discarded set with total weight o(n).

Proof. Start after the negligible full-price exclusions of §§1,3,5, so r_kappa<=R_0=ceil(C'_delta log ell), X<=5, and the original neglected external price is O_delta(1/ell). For M large beta_0=R_0^{-2}>=kappa. Define deterministic integer bounds while R_j>R:
\[
 \beta_j=R_j^{-2},\qquad R_{j+1}=\lceil C_\delta(1+2\log R_j)\rceil .
\]
Choose R large enough that R_{j+1}<=R_j/2 whenever R_j>R, and R>=16/delta. Stop at the first J with R_J<=R. Each step starts with at most R_j factors above the previous threshold (kappa for j=0). Raising the threshold to beta_j discards price at most R_j beta_j=1/R_j per remaining row. The total accumulated loss up to any step is bounded by
\[
 \sum_{j<J}1/R_j\le 2/R,
\]
since the reversed sequence of R_j grows at least geometrically and its last member exceeds R. Hence every still retained overloaded row has x_beta_j>2+delta/2 for sufficiently large M. Apply (18) at each step to discard rows of rank >R_{j+1}. Their full price is <=5, so the summed full-price cost of all steps is at most
\[
 O_\delta(n)\sum_{j<J}R_j^{-8}\le O_\delta(nR^{-8}).
\]
This bound is uniform in J; there is no factor equal to the number of iterations. At termination increase the price threshold once more to the fixed beta_*=R^{-2}, which is at least the last beta_j. The rank cannot increase and the additional discarded price is at most R beta_*=1/R. The same argument works if the loop starts already below R. Together with the initial o(n) and o(1) losses this proves (19). □

**Corollary (uniform tightness of small external price).** Let A_delta be the set of overloaded unsaturated rows before exclusions. Then
\[
 \boxed{
 \lim_{\beta\downarrow0}\limsup_{M\to\infty}
 \sup_{A,I,z:\Phi_A\ge0}
 \frac1n\sum_{a\in A_\delta}\sum_{\substack{p>U\\z_p\le\beta}}z_pv_p(a)=0.
 } \tag{20}
\]
For beta=R^-2 the sum is at most (3/R+O_delta(R^-8)+o(1))n by (19) and the full-price bound on discarded rows; monotonicity and R→∞ prove the double limit. This controls actual source load, not reciprocal mass. The supremum is over the fixed logarithmic density range and the permitted arbitrary shifts.

### 10.3. What this changes for the full dual inequality

To prove the full coefficient it now suffices to establish the following finite-significant-rank transfer, for each fixed integer R and fixed positive price floor beta (or only beta=R^-2 for all sufficiently large R):

Let Y(a)=s_{h(a)}+sum_{p>U,z_p>beta}z_pv_p(a) be the truncated load. For externally squarefree source rows T with s_h<1 and r_beta<=R, of cardinality <=n, prove
\[
 \sum_{a\in T}(Y(a)-2)_+\le P_{\rm unsat}(Y)+o(n). \tag{21}
\]
It is sufficient to prove (21) for rows additionally satisfying the surviving zero/one rare-factor restrictions of §8. Here the actual target hinge of Y is restricted to the very same U-profiles with s_h<1, and P_unsat(Y)<=P_unsat(X). The rows in T need not have small total rough rank; low-price and zero-price factors may be arbitrary and numerous. This distinction prevents direct application of Denis's bounded rough-rank theorem.

Indeed fix delta>0, discard the negligible classes and the O_delta(nR^-8) price exception of Theorem 6, and apply (21) to the remaining overloaded unsaturated rows. Their total (X-2)_+ is bounded by P_unsat(X)+(3/R+O_delta(R^-8)+o(1))n. Nonoverloaded unsaturated rows have positive excess at most delta per row. Combine with the saturated estimate (1), using disjoint target profile penalties. First M→∞, then R→∞, then delta→0 gives Phi_A<=2n+o(n). This is a genuine reduction with fixed parameters, not an assumption that the rank grows slowly enough for an arbitrary fixed-rank proof. It does not add a second use of the target penalty.

We have not proved (21), and the same root-bank obstacle can remain even for fixed significant rank: canonical multiplicities of a significant divisor can be large because omitted factors of low or zero price fill the remaining product. Replacing the source by a set of distinct significant divisors loses these multiplicities. The universal coefficient and original root-deficit assertion remain open. This addendum supersedes only the limitation about growing iteration depth in §7; it does not claim fixed significant rank for the untruncated price or the entire source factorization.

Wolfram checked the geometric bounds underlying the uniform iteration and the fixed-margin inequality: actual output {2/r, 256/(255*r^8), True}. See ../../code/wolfram/verify_708_rank_bootstrap.wl and ../../results/rank_bootstrap_output.txt. The uniform counting argument is analytic.
