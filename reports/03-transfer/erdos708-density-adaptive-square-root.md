# Density-adaptive coefficient two up to a square-root logarithmic deficit

30 November 2026. Follow-up to [second-maximum payment](erdos708-second-maximum-payment.md).

## 0. Main theorem and scope

Write \(L=\log M,\ D=\log L,\ t=\log(M/n)\). For every fixed \(0<c<1\), consider arbitrary sequences of instances satisfying
\[
 \boxed{\frac{t}{(\log D)^2}\longrightarrow\infty,\qquad
                   t\le c\sqrt L.} \tag{1}
\]
Then, uniformly in the source A of n distinct positive integers in [1,M], the shift of the positive target interval I of M consecutive integers, and every vector of prices in [0,1],
\[
 \boxed{\Phi_A(X)\le2n+o(n),\qquad \tau(A,I)\le2n+o(n).} \tag{2}
\]
The little-o is along (1), or uniformly if a specified diverging lower bound for t/(log D)^2 is imposed. This includes every fixed logarithmically sparse range and many sequences denser and sparser than it. For instance, eventually
\[
 M\exp(-c\sqrt{\log M})\le n\le
 M\exp(-(\log\log\log M)^3)
\]
is a concrete such range. No claim is made for all t=o(L), all positive densities, or the universal g(n) asymptotic.

Unlike the original fixed-rank route, this report re-establishes the needed rank and rarity inputs at the adaptive scale and then uses the singleton payment directly at a moving price threshold. The proofs below use standard Mertens and Chebyshev estimates, the dimension-one sieve fundamental lemma, and the elementary upper Selberg sieve. The final payment is the fully written argument in §§2–7 of the companion report, with every required parameter checked here. This is a written analytic derivation, not an independent external review or a Lean formalization.

## 1. Parameters, moments and excluded source rows

Put
\[
 B=\max(t,D),\quad \ell=\log B,\quad
 f=\min(\ell,\sqrt{t/\ell^2}),\quad \kappa=1/(\ell f),
 \quad \lambda=B^{-4}.
\]
Condition (1) gives t/ell²→∞ (if t>=D this holds automatically); hence f→∞, f<=ell and
\[
 \ell^2 f=o(t),\qquad \kappa\ell=o(1).
\]
Fix \(a_0=\zeta=(1-c^2)/4>0\); then \((1+a_0)c^2<1-\zeta\). Set
\[
 V=\log U=\max((1+a_0)B,L/(B^2\ell)),\qquad
 P_0=M^{\kappa/4},\qquad H_*=U^{200\ell}.
\]
Here \(V_U=\prod_{p\le U}(1-1/p)\asymp1/V\) is a different symbol from V. The parameter estimates used throughout are
\[
 \begin{gathered}
 V=o(L),\quad V\to\infty,\quad
 \mu_{\rm all}:=\sum_{U<p\le M}1/p=O(\ell),\\
 V/L=O(B^{-1}),\quad
 D V/L\le O(D/\sqrt L+1/(B\ell)),\\
 \ell^j D V/L=o(1)\quad\text{for every fixed }j,\qquad
 H_*=M^{o(1)},\quad \log H_*/\log P_0=o(1). \tag{3}
 \end{gathered}
\]
Indeed B<=c sqrt L for large M (since D is negligible), B>=D, and V>=L/(B² ell). For the second bound use V/L<=C B/L+1/(B² ell). Since B<=c sqrt L, the first term after multiplication by D is O(D/sqrt L), and the second <=1/(B ell). Powers of ell are negligible compared with B, and ell=O(D). The last bound follows from kappa>=ell^-2 and ell³ V/L=o(1).

Write \(J=(0,M]\cap\mathbb Z\), \(X(v)=\sum_{p\le M}z_pv_p(v)\), \(F(x)=(x-1)_+\), \(P=\sum_{b\in I}F(X(b))\), \(\Phi_A=\sum_A X-P\). Assume \(\Phi_A\ge0\); otherwise the dual claim is trivial. Expansion of \((3/2)^{\Omega}\) in nonnegative divisor increments gives
\[
 M^{-1}\sum_J(3/2)^{\Omega(v)}\ll L^{1/2}.
\]
Consequently by Jensen \(\sum_A X\le\sum_A\Omega=O(n(t+D))=O(nB)\), and P<=C nB.

The following three source classes have total full price o(n), uniformly:

* External squares p²|a with p>U: their number is O(M/U); multiply by the maximum price O(L). If B<=L^(1/4), then V>=L^(1/2)/ell>>t+D. Otherwise D=o(B), t=B, V>=(1+a0)B and t+D-V<=-a0 B+o(B). Thus ML/U=o(n).
* Omega(a)>C B for sufficiently large absolute C: the moment bound gives number O(M L^(1/2) exp(-CB log(3/2))); multiply by O(L) and use t,D<=B.
* Exact U-smooth part h(a)>M^(1-zeta). With theta=1/V, the reciprocal sum of these smooth integers is
\[
 \sum_{h>M^{1-\zeta},\,P^+(h)\le U}1/h
 \ll V\exp(-(1-\zeta)L/V).
\]
This follows by Rankin and the Euler product \(\prod_{p\le U}(1-p^{-1+\theta})^{-1}\ll V\). To bound the product relative to \(\prod(1-1/p)^{-1}\), its log ratio is O(1) since \(p^\theta-1\ll(\log p)/V\) and \(\sum_{p\le U}\log p/p=O(V)\). The count times O(L) is bounded by M L times the displayed reciprocal sum. If V=L/(B² ell), the negative exponent is -(1-zeta)B² ell. If V=(1+a0)B, that branch forces B>>D (indeed B³ ell>=L/(1+a0)), so t=B and
\[
 (1-\zeta)L/V\ge\frac{1-\zeta}{(1+a_0)c^2}B>(1+\epsilon_c)B
\]
for some fixed epsilon_c>0. In either case the total is o(n).

These exceptions are removed only from the source, not the target. Henceforth retained rows have h<=M^(1-zeta), N=M/h>=M^zeta, squarefree external factors and X<=C B. Denote the exact profile price by s_h=X(h).

## 2. Sieve estimates uniform in the shift

For a positive real half-open interval K of length H, let R_U(K) count the integers with no prime <=U. We use
\[
 \begin{array}{ll}
 R_U(K)\ll H/\log(2\min(U,H)),&H\ge1,\\
 R_U(K)\gg H V_U,&H\ge U^{c_0},\\
 R_U(K)=(1+O(B^{-90}))H V_U,&H\ge H_*,
 \end{array} \tag{4}
\]
where c0 is an absolute fixed sufficiently large integer. For clarity, the last two estimates follow from the standard dimension-one fundamental lemma (see T. Tao, [254A Notes 4, Corollary 19](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/)). The divisibility count on any interval is H/d+O(1), g(d)=1/d, and Mertens provides the dimension condition. With sieve level U^s the fundamental lemma has relative main-term error O(e^-s) and absolute remainder O(U^s). For the lower bound take a sufficiently large fixed s and c0>=2s; for the relative bound take s=100 ell and H>=U^(200 ell). Since V=log U tends to infinity much faster than ell, the remainder relative to H V_U is negligible compared with B^-90. The elementary upper Selberg sieve uses level R=floor(min(U,H^(1/8))), gives H/G(R)+O(R^4) with G(R)=sum_{d<=R}mu(d)^2/phi(d)>>log R, and small H are handled trivially. This proves the first estimate. All estimates count ordinary interval divisibility; they have no upper restriction on the interval start.

If H>=P0 and E0 is any subset of (U,H] with reciprocal mass o(1), then
\[
 \#\{v\in K:\ v\text{ avoids primes }\le U\text{ and }E_0\}
                       =(1+o(1))HV_U. \tag{5}
\]
Indeed subtract the union of extra divisible sets. For H/p>=H_* the total cost is O(HV_U mu(E0)). Otherwise p>H/H_* and log p~log H. In bands 2^j<=H/p<2^(j+1), Chebyshev bounds the number of primes by O(H/(2^j log H)); (4) then gives total count
\[
 \ll (H/\log H)(1+\log\log U+\log H_*/\log U).
\]
Its ratio to HV_U is O(D V/log H+log H_*/log H)=o(1) uniformly by (3), H>=P0 and kappa>=ell^-2. This proof does NOT exclude primes >H on short windows.

## 3. Saturated small profiles

The actual target hinge is divided into P_sat on s_h>=1 and P_unsat on s_h<1. For every retained saturated source profile h, exact U-profile counting on both intervals gives (4) with relative error O(B^-90) for the full quotient N, and for each external prime p<=N/H_* after division by hp. The target hinge is linear there:
\[
 F(X(b))=s_h-1+\sum_{p>U}z_pv_p(b).
\]
Since N>=M^zeta and H_*=M^o(1), there is at most one source prime p>N/H_*>sqrt N, of price <=1. Comparing actual source multiplicities to the corresponding target bank capacities, and summing across disjoint h, yields
\[
 \sum_{a:s_h\ge1}X(a)-P_{\rm sat}
       \le2|A_{\rm sat}|+o(n). \tag{6}
\]
The error is O(B^-90 sum_A X)=o(n), plus the source exclusions. Target external powers only add capacity.

## 4. Rare pool decomposition and second maximum

Let S={p>U:z_p>kappa}. First the reciprocal mass of S intersect (U,P0] is
\[
 <\exp(-t/(4k)),\qquad k=\lceil2/\kappa\rceil. \tag{7}
\]
Proof: otherwise choose a subset S' of reciprocal mass lambda0+O(1/U), lambda0=exp(-t/(4k)). This is possible by adding primes one at a time; log U>>t/k, so 1/U=o(lambda0). For j=k,k+1 all j-fold distinct products <=P0^(k+1)<=M^0.6 for large M. The sum over I of binomial(N(b),j), where N(b) counts S'-primes, equals M times their elementary symmetric reciprocal sum plus error O(M^0.6); the products are distinct. The symmetric sum at k is (1-o)lambda0^k/k!, because repeats lose at most O(k²/(U lambda0)); the next sum is <=(lambda0+1/U)^(k+1)/(k+1)!. Use
\[
 1_{N=k}\ge {N\choose k}-(k+1){N\choose k+1}.
\]
There are at least M exp(-t/4-o(t)) positions with N=k, since k log k=o(t) and t=O(sqrt L). They have X>=k kappa>=2, contradicting P=O(M e^-t B). Indeed log B=ell=o(t). This proves (7); the bound is o(B^-4) since t/(k ell)→∞.

Put those small significant primes into E. Divide remaining significant primes into price bands of width kappa²; at most O(ell^4) bands. In each band put into E the initial (smallest) segment of reciprocal mass lambda=B^-4 (within 1/P0) or the whole band if its mass is less than lambda. The remaining primes are G, regular. Then
\[
 \mu(E)=O(B^{-4}\ell^4),\quad
 \mu(S)=O(\log\ell),\quad e^{\mu(S)}=\ell^{O(1)}. \tag{8}
\]
The second estimate follows from (7), Mertens on (P0,M], and log(4/kappa)=O(log ell). Each regular prime has a pool of smaller primes of comparable price in its own band.

**Second-maximum inequality.** For any ordered sequence of regular primes p1<=...<=pm (m>=2), allowing repetitions,
\[
 \Big(\prod p_i\Big)p_{m-1}\le M
                \quad\Longrightarrow\quad\sum z_{p_i}\le1+o(1). \tag{9}
\]
Here and below the error is uniform. To prove it, assume the sum exceeds 1+sigma for fixed sigma>0. Since p_i>P0, m<=4/kappa=O(ell f), and downward rounding of all prices costs O(m kappa²)=o(1). Replace the largest occurrence by q from its price pool, the others by a squarefree product d of distinct smaller pool primes, all different from q. Each pool has mass lambda. Total sum of 1/(qd) over such choices is >=exp(-O(m ell+m log m))=exp(-o(t)), by the factorial bound for distinct choices; repeated choices have negligible relative weight O(m²/(P0 lambda)). All qd<=prod p_i and H=M/(qd)>=max_{r|d}r>=P0.

For each q,d count target multiples of qd without additional E-primes (other than q) up to max prime of d. The forbidden primes are <=H, and elementary counts of multiples give bank size >=H(1-2mu(E))-1. For each q these banks are disjoint: their d specifies the first m-1 distinct E-primes excluding q. Each bank has X>=1+sigma/2. A target b can be credited to at most X(b)/kappa different q and hence to at most O_sigma(F(X(b))/kappa) banks. Summing sizes yields P>=M exp(-o(t)), absorbing kappa since log(1/kappa)=o(t). This contradicts P=O(M e^-t B). Thus (9) follows for all fixed sigma. This proves the regular group bound anew; it is not a formal substitution of a density parameter into the old log-range theorem.

## 5. A family payment lemma and elimination of high full rank

For later use record the following common-root comparison. Select source rows with s_h<1, assigning each an anchor d|a/h, nonempty squarefree and supported on some external set F0. It has at most r prime factors, contains its root p with z_p>=theta>0, satisfies X(hd)>=1+sigma, and
\[
 d^2/p\le N/U^{c_0}. \tag{10}
\]
Suppose for each label h,p,d the actual source multiplicity is <= b0 NV_U/d. Then the total number of assigned rows is
\[
 \ll_\sigma P_{\rm unsat}\theta^{-1}2^r e^{\mu(F_0)} b_0. \tag{11}
\]
Proof: for fixed h,p and distinct labels d the banks C_d={b in I:h(b)=h,d|b} have sizes comparable to NV_U/d by (4),(10). Their pairwise intersections have length >=U^c0 after dividing by h[d,d']; indeed [d,d']<=dd'/p<=N/U^c0. For fixed d, summing gcd(d,d') and the complementary primes gives
\(\sum_{d'}1/[d,d']\le (2^r/d)\prod_{q\in F_0}(1+1/q)\).
Thus Cauchy–Schwarz gives union size >=C NV_U sum_d(1/d)/(2^r exp(mu(F0))). Credit this union by root price z_p. At each b there is only one exact h; the credited roots are distinct primes dividing b, their weights sum <=X(b), and every credited b has X>=1+sigma. Hence their sum <=(1+sigma)F(X(b))/sigma. Summing this single actual unsaturated penalty and comparing the source multiplicities proves (11). No restriction is made on target factorization.

Fix 0<delta<=1 and consider unsaturated rows with X>2+delta. We claim those with r_U>=C_delta ell have total full price o_delta(n). Work on the retained canonical rows of §1. For a dyadic strip m<=r_U<2m with m>=C_delta ell, discard floor(eta r_U) cheapest external factors, eta=delta/64. Their price is at most eta X. Discard also all remaining external prices below theta=delta/(64 C B), where C B bounds full rank. The lost second price is <=delta/64. The retained load including h is >2+delta/2.

Partition the remaining external factors into two blocks by successive insertion into the smaller current product. Each block d_i with largest prime p_i satisfies d_i²/p_i<=V0, the product of all retained external factors (the final larger block was no larger than the other just before its last insertion). The two block prices including h sum to at least the retained load, so one block d is saturated above 1+delta/4, nonempty since s_h<1. At least k+1 omitted external factors remain, where k=floor(eta m/2)>=c0 for large M. Hence V0<=N/U^(k+1), giving (10).

For each h,p,d label, choose any k of its omitted factors; an additional omitted factor >U ensures that after division by their product v and hd the canonical quotient length is >=U. By (4), summing over all such v gives actual demand <= C NV_U/d * mu_all^k/k!. This is a uniform bound on multiplicities. Use (11), r<=2m, mu_all=O(ell). Stirling gives
\[
 2^{-2m}e^{-\mu_{\rm all}} k!/\mu_{\rm all}^k\ge B^{12}
\]
for all m>=C_delta ell by taking C_delta large: k>=eta m/3, so the logarithm is at least k log(k/(e mu_all))-2m log2-mu_all, and its linear coefficient in m can be made arbitrarily large. Empty support strips are trivial. Since P_unsat<=P=O(nB) and theta^-1=O_delta(B), (11) bounds each strip by O_delta(nB^-10) rows. Their full price is O(B) each, and the O(ell) strips contribute o(n). This proves the claim.

Now (6) and Phi>=0 imply
\[
 P_{\rm unsat}\le2|A_{\rm sat}|+\sum_{s_h<1}X(a)+o(n)
                    =O(n\ell). \tag{12}
\]
For the last bound apply the high full-rank claim with delta=1: the remaining source unsaturated rows either have X<=3 or r_U=O(ell), hence X=O(ell) since external factors are squarefree. This uses actual source weights.

## 6. Significant rank and low total rank

For a fixed delta discard the o(n)-price high-rank rows from §5. On the remaining unsaturated overloads
\[
 r_U=O_\delta(\ell),\quad
 Y(a):=s_h+\sum_{p\in S,p|a}z_p=X(a)-o_\delta(1),
\]
because kappa r_U=O_delta(1/f)=o(1). The definition of Y on the target uses valuations, not first occurrences.

The number of significant factors r_S can be further reduced to O_delta(log ell) with o(n) full-price loss. Repeat the pruning argument of §5 using only S, starting with Y>2+delta/2, a sufficiently small fixed fraction eta'=delta/128, and no additional deletion of low prices. Each remaining root has price >kappa. For m<=r_S<2m with m>=C'_delta log ell, the conditional demand factor is mu(S)^k/k!, k=floor(eta' m/2), and the root union factor is 2^r exp(mu(S)), r<=2m. Use (8), mu(S)=O(log ell). The same explicit Stirling inequality gives gain >=ell^12. Formula (11) with budget (12) and theta=kappa>=ell^-2 yields O_delta(n ell^-9) rows per strip. Each has full price O_delta(ell), and O(log ell) strips suffice. Thus the excluded full price is o(n). This compression is only used at the indicated growing rank, not at a fixed total rough rank.

We need another exclusion: for any fixed C1>0, retained overloads with full r_U<=C1 log ell have full price o(n). The proof uses the following bounded intersection sum for significant anchors d supported on S of rank r=O_delta(log ell) with common root p, and
\[
 d\le N^{2/3},\qquad d^2/p\le N.
\]
Their banks have individual sizes comparable to NV_U/d by (4) because N/d>=N^(1/3)>=M^(zeta/3). For pair intersections of quotient length >=U the gcd sum in §5 works, with factor 2^r exp(mu(S))=ell^{O_delta(1)}. For short intersections put d=p u, d'=p v, W0=sqrt(N/p); u,v<=W0. Length H'=W0²/[u,v]<U implies gcd(u,v)=1 (otherwise H'>=gcd>U). For fixed d, in a dyadic band 2^j<=H'<2^(j+1), v lies in a multiplicative interval of ratio 2 and v>=W0/U>=M^(zeta/12) for large M, since p<=N^(2/3). Select its largest prime, at least M^(zeta/(12r)), and fix the complementary product. Chebyshev bounds the prime reciprocal mass in that interval by O_zeta(r/L); summing complements costs exp(mu(S)). Thus the v-reciprocal mass in the band is O_zeta(r exp(mu(S))/L). The upper estimate (4) bounds the total intersection count in the band by
\[
 O_\zeta((N/d)\,r e^{\mu(S)}/(L(1+j))).
\]
Summing j<=log_2 U and dividing by NV_U/d costs O_zeta(r exp(mu(S)) D V/L)=o(1) by (3),(8). Consequently the full second-moment bound is O_delta,zeta(ell^{C2} NV_U sum_d1/d) with a fixed C2. Cauchy–Schwarz and the same root-weight argument as (11) apply with a factor ell^{O_delta,zeta(1)} instead of 2^r exp(mu(F0)). In particular no assumption of relative asymptotics on the short intersections was made.

Choose a saturated significant block from each of the low-total-rank rows by inserting significant factors in decreasing size order into the smaller current product. For a nonsingleton block the last (smallest) inserted prime p_min satisfies d²<=V0 p_min, where V0 is the full significant product; hence d<=N^(2/3) since p_min<=sqrt d. For the smaller block the simpler d²<=V0 suffices. The largest prime p always satisfies d²/p<=N. If a saturated singleton p>N^(2/3) is chosen, instead choose the other block: its load with h is >1+delta/2 since the removed price is <=1, and its product <=N/p<N^(1/3). So a saturated anchor of the required size exists.

Given h,d and H=N/d>=M^(zeta/3), every possible source cofactor is U-rough, squarefree, and has at most C1 log ell factors. Its number is
\[
 \ll_{\delta,\zeta,C_1}(H/L)\exp(O_{C_1}((\log\ell)^2)).
\]
For integers <=sqrt H the trivial count suffices; otherwise select a largest prime at least H^(1/(2C1 log ell)), fix the complement, and use Chebyshev. The reciprocal sum of complements with at most C1 log ell primes >U is bounded by (1+mu_all)^(C1 log ell+1)=exp(O((log ell)^2)), including the empty product. Dividing this cofactor count by HV_U gives demand factor <=(V/L) B^{o(1)}=B^-1+o(1) by (3). The union and root estimate with budget (12), kappa^-1<=ell², and poly(ell) intersection factor gives o(n/ell) rows. Their price is O_delta(ell), proving the exclusion.

It follows that outside negligible full-price exceptions the product u0 of the non-S external factors is >=U^c0: otherwise fewer than c0 such factors are present, and the compressed significant rank makes the total rank O_delta(log ell). The low-total-rank exclusion applies. This conclusion is about the surviving source rows, not about the target.

## 7. Rare separation at the new scale

If a surviving overload has two distinct rare factors e1,e2 from E, start the two significant blocks with e1 and e2 separately, then insert other significant factors into the smaller product. The invariant d²/p<=V0 (p largest in its block) still holds: if the final larger block was never enlarged it is a singleton, otherwise use its last insertion. The two rare factors lie in different blocks. One block has load with h >1+delta/4, and V0<=N/u0<=N/U^c0, so (10) holds. The omitted rare factor e outside the chosen d satisfies N/(de)>=u0>=U^c0. For fixed h,d, its canonical multiplicity is <=C NV_U/(de) by (4). Summing over omitted e gives the uniform demand factor b0<=C mu(E). Apply (11) with rank O_delta(log ell), theta=kappa and F0=S. In view of (8),(12), the number is <=n B^-4 ell^{O_delta(1)}, which is o(n/ell). Full price O_delta(ell) gives negligible source weight. In particular at most one rare significant factor remains.

The identical argument proves a second exclusion, for each fixed sigma>0: a surviving row with a rare e and a nonempty regular anchor d satisfying
\[
 s_h+\sum_{p|d}z_p\ge1+\sigma,\qquad
                 d^2/p\le N/U^{c_0}\quad(p|d)
                                                        \tag{13}
\]
has negligible aggregate full price. Here the omitted e is outside d automatically, and the same u0 gives the required quotient length. The proof spends the actual P_unsat only to show negligible source weight; it does not add its lower bound to the subsequent payment.

## 8. Transfer without fixed-rank bootstrap

On the remaining unsaturated overloaded rows let Y be the moving-threshold load of §6 (on the target it is s_h plus the retained z_p times valuations). Its difference from X is o_delta(1) per source row. There is at most one rare factor, and (9) holds for its regular factors. The proof of the companion report [Second-maximum payment](erdos708-second-maximum-payment.md), §§2–6, applies directly with S=E union G, beta replaced by kappa, and N>=M^zeta rather than the previous N=M^(1-o(1)). For transparency, all hypotheses needed in that transfer are:

* actual overload Y>2+delta/2, s_h<1, squarefree source external factors, at most one rare e;
* one-rare balanced regular-anchor exclusion (13) and u0>=U^c0;
* relative rough and sparse-extra-prime sieve (4),(5), with H>=P0 and prohibitions <=H;
* second-maximum inequality (9), price <=1, and N>=M^zeta.

They have all been established here. The transfer uses no bounded rank on the target and no fixed rank on the source. The sole earlier use of a fixed significant rank was to bound the total source price in the saturated expanded-profile payment. Here the same bound follows directly: after deleting the second largest regular factor, (9) bounds the remaining regular load by 1+o(1), hence the full regular load <=2+o(1), also true with at most one regular prime. With s_h<1 and at most one rare prime, Y<=4+o(1). All source charge sums are therefore O(n), so the uniform o(1) relative sieve errors still cost o(n).

For completeness the three payments are as follows. At each exact h split E at N^(1/3), write Y0 for Y with large rare prices removed, and split F(Y)=Delta+F(Y0), Delta=F(Y)-F(Y0). Divide the latter by the first small rare factor e (or e=1), and whether its expanded base s'=s_h+z_e (or s_h) is >=1.

For a rare source e and regular product d with largest p1, (13) eliminates d/p1<=e because s_h+regular load>1+delta/2 and d²/p1<=ed<=N/u0. Thus e²p1<N, e<sqrt N. If e>N^(1/3), p1<e and (9) gives regular load <=1+o(1). Pay its entire excess by (s_h+z_e-1)_+ through the h,e bank of length N/e>=sqrt N. The sum of these singleton charges on any target is <=Delta by superadditivity of (w-c)_+ for c>=0.

For a small rare source e with s'>=1, use the disjoint target first-small-rare profile; put N_e=N/e and T_e=max(e,P0)<=sqrt N_e. The target profile count and every regular-p count with p<=N_e/T_e have quotient length >=max(e,P0); all smaller rare prohibitions are <=e and have mass o(1). Estimate (5) compares their actual multiplicities. Pay s'-1 plus all regular prices at p<=N_e/T_e, which is bounded by F(Y0) on that target profile. The omitted source prime above this threshold is unique and costs <=1, so the payment covers (Y-2)_+.

For a remaining unsaturated expanded source profile s'<1 (including e=1), the regular factors q1>q2>... number at least two. Deleting q2 leaves regular load <=1+o(1) by (9), so pay (s'+z_q2-1)_+. Label h,e,q2 has quotient length N/(e q2)>=sqrt(N/e)>=N^(1/3)>=P0. For e=1 forbid all small rare primes; for e>1 forbid only smaller ones. They are <=H, so (5) gives target capacity >=(1-o) times full assigned source multiplicity. Sum singleton charges on a target:
\[
 \sum_{q|b}(s'+z_q-1)_+\le(s'+\sum_{q|b}z_q-1)_+\le F(Y_0(b)),
\]
where q are regular distinct primes. The same target number may contain many regular primes and extra rare factors; the inequality is pointwise. This pays all such sources simultaneously, since first-small-rare profiles are disjoint.

The first resource was the actual Delta; the other two use disjoint parts of actual F(Y0). Therefore their sum is exactly P_unsat(Y). The omitted source rows have negligible full price, and low external prices cost o_delta(n) by §6. Nonoverloaded unsaturated rows have excess <=delta n. Thus
\[
 \sum_{a:s_h<1}X(a)-P_{\rm unsat}(X)
                \le2|A_{\rm unsat}|+\delta n+o_\delta(n).
\]
Here P_unsat(Y)<=P_unsat(X). Add (6), let M→∞ and then delta→0. This proves the dual part of (2) for (1), including the original log-range theorem without invoking the fixed-depth or uniform fixed-rank bootstrap. The two methods of proving the final transfer are consistent.

## 9. Integer conclusion and remaining boundaries

Apply the slack LP and large-prime peeling/repair of the companion report, §8. In (1), n=M^(1-o(1)), so peeled primes p>4n have exponent one and each peeled row uses at most two fresh positions upon restoration. The number of retained prime constraints pi(4n)=o(n). The LP dual is exactly the capped-price functional bounded in (2); rounding fractional u_b up and filling the remaining integer valuation deficits at most the paid slacks costs o(n) beyond that bound.

If the peeled remainder n0 has positive limiting proportion of n, its deficit t0=t+O(1) still satisfies (1) with any slightly larger fixed c'<1. If n0=o(n), use the known universal linear cover bound for the remainder and restore the peeled rows. The usual subsequence argument provides a uniform o(n). Thus the ordinary integer bound in (2) is proved, not merely a dual certificate.

The restriction t<=c sqrt L arose from making both the external-square tail and large smooth-profile tail negligible: V must exceed t by a margin, while (1-zeta)L/V must also exceed t by a margin. This proof does not bypass their conflict at t above sqrt L. The lower restriction t/(log D)^2→∞ comes from making the sparse pool group contradiction uniform while retaining kappa ell=o(1). For constant density or t much smaller than this threshold we have not proved a replacement group theorem. We also have not bridged from this square-root-deficit range to Denis's independent sparse polynomial threshold. The universal asymptotic remains open.

No new finite g(9),g(10) calculations. Denis's repository was read-only. All analytic steps are written here or in the companion transfer proof; no independent audit or formal verification is asserted. The standard sieve fundamental lemma is a cited external theorem, not a new result of this project. There is no claim of literature priority.

## 10. Verification

Wolfram Language exact real-algebraic checks for the choice of parameter a0=zeta, the entropy scale inequality, the high-rank price deletion, and the common-root product condition all returned True in the clean run. See ../../code/wolfram/verify_708_density_adaptive.wl and ../../results/density_adaptive_output.txt. These checks complement the written argument and do not certify its analytic estimates.

| Result | Status |
|---|---|
| Adaptive rarity and second-maximum bound (7)–(9) | Analytic proof |
| Growing-rank and rare-factor exclusions §§5–7 | Analytic proof using standard sieve |
| Uniform capped-price dual bound under (1) | Analytic derivation via singleton payment |
| Ordinary integer product-cover bound under (1) | LP rounding and restoration |
| Unrestricted coefficient two across all densities | OPEN |
