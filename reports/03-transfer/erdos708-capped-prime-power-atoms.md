# Capped prime-power atoms: removing the square-root deficit barrier

30 November 2026. Stage four remains OPEN at high densities. This report gives a written extension of the second-maximum payment through the intermediate sparsity gap. In particular it overlaps the independent polynomially sparse covering theorem. The proof does not require negligible source mass of external prime squares.

## 1. Result and setup

Let A be n distinct positive integers <=M, J=[1,M] intersect Z, and I any positive interval of M consecutive integers. Write L=log M, D=log L and t=log(M/n). For 0<=z_p<=1 (p<=M) put
\[
 X(v)=\sum_{p\le M}z_pv_p(v),\quad F(u)=(u-1)_+,\quad
 P_I(X)=\sum_{b\in I}F(X(b)),\quad
 \Phi_A(X)=\sum_A X-P_I(X).
\]
Our new range is
\[
 \boxed{t/(\log D)^2\longrightarrow\infty,\qquad t\le L/4.} \tag{1}
\]
In this range we prove
\[
 \Phi_A(X)\le2n+o(n),\qquad \tau(A,I)\le2n+o(n). \tag{2}
\]
All errors are uniform in shifts, sources and prices along (1). For the dual assertion alone our parameter estimates actually hold with t<=3L/10, which provides room for large-prime peeling in the integer step.

We read [second maximum payment](erdos708-second-maximum-payment.md), [density-adaptive square-root proof](erdos708-density-adaptive-square-root.md), and [significant rank separation](erdos708-significant-rank-separation.md). The second-maximum and anchor arguments are adapted to full prime-power atoms below; in particular we do not simply import their squarefree-source hypotheses. The fixed significant-rank bootstrap is not needed. Standard analytic inputs are Mertens estimates, Chebyshev prime counting, and the dimension-one fundamental lemma of sieve theory (e.g. T. Tao, 254A Notes 4, Corollary 19, https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/). Independent review and formal verification have not been performed.

## 2. Exact reduction: cap the price of an entire prime base

Define
\[
 w(p^j)=\min(jz_p,1),\qquad Z(v)=\sum_{p\le M}w(p^{v_p(v)}),
\]
where w(p^0)=0. If X(v)>Z(v), some term in Z equals one, hence Z(v)>=1. In all cases
\[
 F(X(v))-F(Z(v))=X(v)-Z(v).
\]
The latter difference is a nonnegative linear combination of indicators 1[p^j|v], since the increments of (jz_p-1)_+ are nonnegative. For every j, the number of multiples of p^j in I is at least floor(M/p^j), which dominates the source count. This remains true for j with p^j>M, whose source count is zero. Therefore
\[
 \boxed{\Phi_A(X)\le\Phi_A(Z).} \tag{3}
\]
This is exact, with no asymptotic error. Target numbers may be arbitrarily large. It is enough to bound the capped witness Z, and we may assume Phi_A(Z)>=0. We use a full external atom q=p^j (p>U, p<=M) with valuation exactly j and weight w(q)<=1. Distinct atoms of a single integer have distinct prime bases. A full atom is not treated as j independent factors. This distinction is essential.

## 3. Parameters and moderate profiles (no square exception)

For the proof allow t<=3L/10 and the lower condition in (1). Set
\[
 B=\max(t,D),\quad \ell=\log B,\quad
 f=\min(\ell,\sqrt{t/\ell^2}),\quad
 \kappa=(\ell f)^{-1},\quad \lambda=B^{-1},
\]
\[
 V=\log U=\max(2D,L/(B^2\ell)),\quad
 P_0=M^{\kappa/4},\quad H_*=U^{200\ell},\quad \zeta=1/5.
\]
As in the earlier adaptive proof, t/ell²→infinity, f→infinity, kappa ell=o(1), kappa>=ell^-2, and ell² f=o(t). We will use
\[
 \begin{split}
 U&\ge L^2,\quad V=o(L),\quad \log H_*/\log P_0=o(1),\\
 DV/L&\le 2D^2/L+1/(B\ell),\\
 \ell^a DV/L&=o(1)\quad(a\text{ fixed}),\\
 V/L&=B^{-1+o(1)}\ \text{as an upper bound}.                 \tag{4}
 \end{split}
\]
For the last bound, when V=2D this branch forces B² ell>=L/(2D), so B is at least a constant times sqrt(L/(D ell)), whence log B is comparable to D and 2D/L<=B^-1 O(D)=B^-1+o(1). On the other branch V/L=1/(B² ell). All other estimates follow directly from B>=D, B<=L and ell=log B. The sum of reciprocals of all possible external full atoms of size <=M satisfies
\[
 \mu_{\rm all}:=\sum_{p>U,\ j\ge1,\ p^j\le M}p^{-j}=O(\ell),
\]
by Mertens since V>=L/(B² ell), and the contribution of j>=2 is O(1/U).

The standard positive-divisor expansion of (3/2)^Omega gives its mean on J as O(L^1/2). Jensen implies
\[
 \sum_A Z\le\sum_A\Omega=O(nB),\qquad P_I(Z)=O(nB). \tag{5}
\]
As before, the class Omega(a)>C B has aggregate full price o(n), for a sufficiently large absolute C: use the same exponential moment and the maximum source price L/log 2. We also discard h(a)>M^(1-zeta), where h is the entire U-smooth part. Here is the new proof that works even when t is a fixed fraction of L.

For theta>0, Rankin and a positive Euler product give
\[
 \sum_{\substack{h>M^{1-\zeta}\\P^+(h)\le U}}1/h
 \le e^{-\theta(1-\zeta)L}\prod_{p\le U}(1-p^{-1+\theta})^{-1}
 \quad(0<\theta<1).
\]
If V=L/(B² ell), take theta=1/V. The product is O(V) by Mertens and sum_{p<=U} log p/p=O(V); the negative exponent is -(1-zeta)B² ell, which dominates t+D+log V. If V=2D, take theta=2/5. Then
\[
 \log\prod_{p\le U}(1-p^{-3/5})^{-1}
 \ll\sum_{m\le U}m^{-3/5}\ll U^{2/5}=L^{4/5}.
\]
The negative exponent is -(8/25)L=-.32 L, strictly larger in magnitude than t<=.30 L. Thus in both branches multiplying the reciprocal tail by M and by L/log 2 gives o(n) aggregate price of the discarded source rows. This does not assume any upper bound on external valuations. Retained profiles have N=M/h>=M^zeta, and retained rows have Z<=CB. We never discard target positions.

## 4. Sieve for exact atoms and sparse marker prohibitions

Put V_U=prod_{p<=U}(1-1/p)~e^-gamma/V. The rough-number estimates, uniformly for a positive real half-open interval K of length H, are
\[
 R_U(K)\ll H/\log(2\min(U,H))\ (H\ge1),\quad
 R_U(K)\gg H V_U\ (H\ge U^{c_0}),\quad
 R_U(K)=(1+O(B^{-90}))H V_U\ (H\ge H_*).                 \tag{6}
\]
Here c0 is a sufficiently large absolute integer, fixed throughout. For completeness the upper Selberg sieve uses level min(U,H^1/8); its error O(H^1/2) is harmless. For the lower and relative estimates use the fundamental lemma at levels U^s, with a fixed large s for the lower bound and s=100 ell for the relative one. Divisor remainders are at most 1 on every interval; the error from summing them is O(U^s) and the relative main term error is O(e^-s). These are negligible at H>=U^(2s) in the relative application. The sieve does not require an upper bound on the interval start.

We will use exact valuation constraints in a bank for any divisor d which is a product of full atoms of distinct bases. On division by hd, the bank is U-rough and must also avoid each prime base of d. Each of these bases exceeds U. There are at most L/log 2 of them (all source labels d<=M). Even with p>H, the number of its multiples in the quotient is at most H/p+1. Thus for H>=U^c0 the extra exclusions cost at most
\[
 O(L(H/U+1))=o(HV_U)                                  \tag{7}
\]
uniformly, by U>=L². In the saturated-profile linear comparison, where there is only one atom, the relative loss for H>=H_* is O(V/U+V/H_*); multiplied by B it is o(1). The point of exact valuation constraints is that banks containing different exponents of the same base are incompatible. For compatible banks, their gcd is a product of shared full atoms, not partial powers.

A second extension is needed for target rare-profile selection. Let B0 be any set of prime powers p^j with p>U, p^j<=H and total reciprocal sum o(1). Assume H>=P0. Then avoidance of these divisibilities in addition to U-roughness leaves
\[
 (1-o(1))H V_U.                                       \tag{8}
\]
For each forbidden power q, use (6) on the quotient by q. Long quotients H/q>=H_* cost O(H V_U sum 1/q)=o(HV_U). For the short quotients group 2^i<=H/q<2^(i+1). The number of prime powers q in the relevant band is O(H/(2^i log H)), since q>H/H_*=H^{1-o(1)}. Indeed the number of all prime powers <=T is O(T/log T), by Chebyshev for primes and O(sqrt T log T) for higher powers. The total short contribution is
\[
 O\left(\frac H{\log H}(1+\log\log U+\log H_*/\log U)\right).
\]
Divide by HV_U and use (4), log H>=kappa L/4, kappa>=ell^-2. This ratio tends uniformly to zero. If exact valuation constraints from (7) are imposed too, the losses add and remain o(HV_U). We always use (8) only for powers <=H coprime to the divided divisor; prohibitions at its own prime bases are handled by (7). No general relative lower bound for short stopping banks is asserted.

## 5. Saturated profiles and the regular group inequality

Write h(v) for the exact U-smooth part and s_h=Z(h). The target hinge is partitioned into P_sat for s_h>=1 and P_unsat for s_h<1. On saturated profiles F(Z)=s_h-1+sum of external full-atom weights. For each retained h and each full atom q<=N/H_* compare exact h,q banks on the source and target using (6),(7). The target relative count is at least 1-O(B^-90)-O(V/U+V/H_*) times the actual source count. The same comparison without the external atom holds for the h bank. Since H_*=M^o(1), at most one source full atom exceeds N/H_*>sqrt N, and it costs at most one. Target exact atoms of one base are mutually exclusive; their price sum is exactly their contribution to Z. Summing over profiles, and using (5) to bound relative-error costs, gives
\[
 \sum_{a:s_h\ge1}Z(a)-P_{\rm sat}\le2|A_{\rm sat}|+o(n). \tag{9}
\]
The rare full atoms defined next are not needed in this comparison.

Let S be the set of significant external full atoms, i.e. w(q)>kappa, of size <=M for purposes of source counting. All significant atoms with exponent >=2 will be called rare; their total reciprocal sum is O(1/U), regardless of their actual source load. For first powers, let S_1 be the primes p>U with z_p>kappa. We show the small part S_1 intersect (U,P0] has reciprocal mass
\[
 <2\max\{e^{-t/(4k)},\,k^3/U\},\quad k=\lceil2/\kappa\rceil. \tag{10}
\]
This replaces the old threshold which required U extremely large relative to t. Otherwise choose a subset of reciprocal mass between a0 and a0+1/U, where a0=max(e^-t/(4k), k³/U). It is o(1) and repeated sampling loses relative O(k²/(U a0))=O(1/k). All products of k or k+1 distinct such primes are <=P0^(k+1)<=M^.6 for large M, and distinct subsets have distinct products. On any interval the summed k-th and (k+1)-st binomial counts equal their reciprocal main terms times M with errors O(M^.6). The inequality 1_{r=k}>=binomial(r,k)-(k+1)binomial(r,k+1) proves at least
\[
 (1-o(1))M a_0^k/k!-O(kM^{.6})
\]
target points have k such primes. At them Z>=k kappa>=2, since distinct bases are counted. Now a0^k>=e^-t/4, k log k=o(t), t<=.30L, so the error is negligible and this lower bound is M exp(-t/4-o(t)), contradicting (5). This proves (10).

In particular the right side in (10) is o(B^-1), since t/(k ell)→infinity and U>=L², B<=L, k=O(ell²). Put all these first powers in E. Divide the other first powers into price bands of width kappa²; in each place the smallest initial segment of mass lambda=B^-1 in E, or the whole band if it has smaller mass. Call the remaining first powers G, the regular primes. Also include in E all significant higher powers. The rare atoms are thus E and the significant atoms S=E disjoint union G. We have
\[
 \mu(E)=O(B^{-1}\ell^4),\qquad
 \mu(S)=O(\log\ell),\qquad e^{\mu(S)}=\ell^{O(1)}.       \tag{11}
\]
Here mu denotes the sum of reciprocal atom values, counting each prime power separately. The second bound follows from (10) and Mertens on (P0,M] plus O(1/U). On target numbers define the same classes using their actual full atoms, also declaring significant higher powers >M rare. Their reciprocal sum is still O(1/U) over all such powers.

For regular primes, including repeated types in the test sequence, the second-maximum inequality is unchanged:
\[
 (\prod_{i=1}^m p_i)p_{m-1}\le M
 \ \Longrightarrow\ \sum_{i=1}^m z_{p_i}\le1+\epsilon_M,\qquad
 p_1\le\cdots\le p_m,\quad m\ge2,\quad\epsilon_M=o(1). \tag{12}
\]
Proof: use the smaller first-power pools in the same price bands. If the sum exceeds 1+sigma, m<=4/kappa and rounding down costs O(kappa). Replace the largest occurrence by a pool prime q and the others by distinct pool primes of product d, distinct also from q. The sum of 1/(qd) over choices is >=exp(-O(m ell+m log m))=exp(-o(t)); collision loss O(m²/(P0 lambda)) is negligible. The quotient H=M/(qd) is >=max prime of d and >=P0. For each q,d count multiples of qd avoiding additional rare FIRST primes up to max prime of d (excluding q and those in d). Elementary union bounds give at least H(1-2mu(E))-1 such points; for each q the banks are disjoint by the ordered first m-1 rare first primes other than q. No exact valuation restriction is needed in this group-contradiction argument: each of the distinct present prime bases contributes at least its first price to Z even if its full exponent is larger. Every point in a bank has Z>=1+sigma/2, and each q can be charged at most once there. Since q has price >kappa, there are at most Z/kappa credited roots at a point. On this overloaded set Z<= (1+2/sigma)F(Z). Hence P_I(Z)>=M exp(-o(t)), contradicting (5). This proves (12) uniformly for each fixed sigma and thus with uniform o(1) error.

## 6. Common-root family bound for full atoms

We give the changed intersection proof, since using prime-only bank intersections without exact valuations would be incorrect. In an unsaturated h profile assign each selected source row an anchor d which is a product of at most r distinct-base full atoms in a set F0, with one full atom q|d as root. Assume
\[
 Z(hd)\ge1+\sigma,\quad w(q)\ge\theta>0,\quad
 d^2/q\le N/U^{c_0}.                                 \tag{13}
\]
For fixed (h,q), banks C_d consist of exact profile h and exact full atoms in d. Their sizes are comparable to NV_U/d by (6),(7). Compatible intersections have length N/[d,d']>=U^c0; incompatible intersections are empty. For fixed d, compatible d' have gcd a product of some full atoms of d. Thus
\[
 \sum_{d'\text{ compatible}}\frac1{[d,d']}
 \le \frac{2^r}{d}\prod_{u\in F_0}(1+1/u)
 \le \frac{2^r e^{\mu(F_0)}}d.
\]
The upper sieve bounds the intersection sizes. Cauchy-Schwarz therefore yields
\[
 |\cup_d C_d|\gg \frac{NV_U\sum_d1/d}{2^r e^{\mu(F_0)}}.
\]
Every point in this union has its root q as an EXACT full atom, so all credited roots over all families with that h are different bases on the point; their weights sum to at most Z(b). There is only one h per point. On the credited union Z>=1+sigma, so the aggregate pointwise charge is <=(1+sigma)F(Z)/sigma. In particular, if the actual source multiplicity of each label is <=b0 NV_U/d, the number of assigned rows is bounded by
\[
 \boxed{|T|\ll_\sigma P_{\rm unsat}\theta^{-1}2^r e^{\mu(F_0)} b_0.} \tag{14}
\]
This is a single-budget argument. It remains valid if target valuations are arbitrarily high. Using only divisibility (without exact root valuation) would not justify the root bound.

## 7. Three source exclusions with full atoms

Fix 0<delta<=1, and consider retained unsaturated rows with Z>2+delta. A full rough rank counts distinct external prime bases, i.e. full atoms. We use the preceding adaptive proof's pruning, checking the changes in multiplicity and intersections.

**High full rank.** In a dyadic strip m<=r_U<2m discard floor(eta r_U) cheapest external full atoms, eta=delta/64; discard all further atoms of price <theta=delta/(64 C B). The lost price is <=eta Z+delta/64, so remaining load exceeds 2+delta/2. Balance the remaining atoms into two blocks by placing each next atom into the currently smaller product. For each final block d with largest atom q, d²/q<=V0, the product of all retained atoms. This is proved by considering the last insertion into the larger final block; the smaller block satisfies d²<=V0. Some block has load including h >1+delta/4. It is nonempty and has root price >=theta. For m>=C_delta ell, k=floor(eta m/2) discarded atoms plus one further discarded atom ensure V0<=N/U^(k+1), hence (13) for large C_delta. 

For a given source label, sum over all k-subsets of omitted atoms with product v. One extra omitted atom implies N/(dv)>=U, and the canonical cofactor is U-rough. By (6), actual source demand is <=C NV_U/d * mu_all^k/k!. This upper bound allows arbitrary exponents and ignores some restrictions; it is not a source probability assumption. Using (14), r<=2m, mu_all=O(ell), and Stirling, the gain 2^-2m exp(-mu_all) k!/mu_all^k is >=B^12 for all m>=C_delta ell, on increasing C_delta. Indeed k>=eta m/3 and the logarithm of that gain is at least k log(k/(e mu_all))-2m log 2-mu_all. Since P_unsat<=O(nB) and theta^-1=O_delta(B), the strip contains O_delta(nB^-10) rows; full price <=CB each and O(ell) strips give o(n). Thus high-rank overloaded rows have negligible full load. In combination with (9) and Phi_A(Z)>=0 this gives
\[
 P_{\rm unsat}\le 2|A_{\rm sat}|+\sum_{a:s_h<1}Z(a)+o(n)=O(n\ell). \tag{15}
\]
For the last equality use the exclusion with delta=1, and s_h<1, w<=1 on all full atoms.

**Significant rank.** On the remaining overloaded rows r_U=O_delta(ell), and the sum of insignificant external weights is O_delta(kappa ell)=o(1). Let Y(v)=s_{h(v)}+sum of significant external full-atom weights (with actual exponents on the target). Repeat the previous pruning on significant atoms only, starting with Y>2+delta/2, root cost >=kappa and fixed smaller eta. Now mu(S)=O(log ell). For m>=C'_delta log ell the same Stirling gain is >=ell^12. By (14),(15) each strip has O_delta(n ell^-9) rows; full price O_delta(ell) each. Hence we may retain only significant rank O_delta(log ell), with o_delta(n) discarded full price.

**Low total rank.** For every fixed C1>0, overloaded rows with full rough rank <=C1 log ell also have aggregate full price o_delta(n). Here we need intersections of short windows, but only in aggregate. Choose balanced significant blocks by inserting atoms in decreasing numerical size. Their largest-atom invariant holds, and a nonsingleton block satisfies d<=N^(2/3) since d²<=V0 times its smallest atom and that atom is <=sqrt d. If a saturated singleton exceeds N^(2/3), choose the other block, which is also saturated because removing one atom costs <=1 and Y>2+delta/2. Thus select anchors with d²/q<=N, d<=N^(2/3) and significant rank r=O_delta(log ell).

For banks with common exact root q, incompatible pairs have no intersection. For compatible pairs the length after division by h[d,d'] is >=1, and when >=U the ordinary compatible-gcd sum in §6 applies with upper sieve (6). For short lengths, write d=q u, d'=q v and T0=sqrt(N/q); u,v<=T0. The quotient H'=T0²/[u,v]<U implies gcd(u,v)=1, since any shared full atom is >U and H'>=gcd(u,v). Fix d; for 2^i<=H'<2^(i+1), v lies in a multiplicative band of ratio 2, and v>=T0/U>=M^(zeta/12) for large M. Select a largest full atom in v, of value >=M^(zeta/(12r)), and fix its complementary product. The prime-power counting bound O(T/log T) implies that this atom's reciprocal sum in the band is O_zeta(r/L). Summing all complementary products gives at most exp(mu(S)); thus the v-reciprocal sum is O_zeta(r exp(mu(S))/L). Applying (6), the sum of intersections in this band is <=C_zeta (N/d) r exp(mu(S))/(L(1+i)). Summing i up to log_2 U and dividing by NV_U/d costs O_zeta(r exp(mu(S)) DV/L)=o(1) by (4),(11). This proves the aggregate second-moment bound of §6 with a factor ell^O_delta(1) instead of 2^r exp(mu(F0)); its root-payment proof is unchanged.

For each fixed anchor d, the source cofactors are U-rough products with <=C1 log ell distinct-base full atoms. With H=N/d>=M^(zeta/3), there are at most
\[
 (H/L)\exp(O_{C_1,\zeta}((\log\ell)^2))
\]
such cofactors: ignore integers <=sqrt H at negligible cost; select a largest full atom >=H^(1/(2C1 log ell)), fix its complement, and use prime-power counting. The truncated reciprocal sum of complements is bounded by (1+mu_all)^(C1 log ell+1). Thus actual demand relative to HV_U is <=(V/L)B^o(1)<=B^-1+o(1), using (4). The root bound with P_unsat=O(nell), kappa^-1<=ell², and the polynomial intersection factor gives o(n/ell) rows and negligible full price. This is the only boundary aggregation in this proof; it does not assert relative transfer of each short window.

It follows that the product u0 of all insignificant external full atoms on a surviving row is >=U^c0: otherwise there are fewer than c0 such atoms, which together with the compressed significant rank would give the excluded low total rank. All these exclusions have been made for a fixed overload margin; no moving delta is required.

## 8. Rare-factor separation with full atoms

If two rare full atoms are present on a surviving source row, they have different bases. Place them in separate initial blocks and balance the other significant atoms into the currently smaller block. The d²/q<=V0 invariant still holds (an initially larger block never enlarged is a singleton). A saturated block with its largest atom root satisfies (13), because V0<=N/u0 and u0>=U^c0. The other block contains an omitted rare atom e of a different base from every atom in d. The canonical quotient N/(de)>=u0, so the number of source rows for fixed h,d with such an omitted atom is at most C NV_U/d times mu(E), by (6) and summing over possible e. This controls actual source multiplicities, not unconditional mass. Equation (14), (11), (15) and r=O_delta(log ell) give O_delta(n B^-1 ell^O_delta(1)) rows, with aggregate full price o(n). Consequently at most one rare significant atom remains.

The same calculation proves, for each fixed sigma>0, that rows with a rare atom e and a regular anchor d (regular primes have exponent exactly one) satisfying
\[
 s_h+\sum_{p|d}z_p\ge1+\sigma,\qquad d^2/q\le N/U^{c_0}
 \quad(q\mid d)
                                                        \tag{16}
\]
have aggregate full price o(n). Indeed e is outside d with distinct base and u0 gives the same quotient slack. These exclusions use P_unsat only to conclude negligible source mass, not as an additional payment in the next section.

## 9. Actual hinge transfer by full-atom second maximum

We detail the modification of the three-resource decomposition from the companion report. On surviving source rows Y>Z-o(1), Y>2+delta/2, s_h<1, at most one rare significant atom e; regular factors are first powers. On the target Y is the sum of the actual significant full-atom prices and s_h. Define, at each retained original h profile, small rare atoms as rare values <=N^(1/3), large rare atoms as those above. Set Y0 by deleting the large rare atom contributions from Y, and Delta=F(Y)-F(Y0). Target numbers are classified by their smallest actual small rare atom e (or e=1 if none). Its expanded base price is s'=s_h+w(e) for e>1, s'=s_h for e=1. All such first-rare profiles are disjoint; multiple target powers of a base are not treated as separate atoms. The actual target hinge is split into Delta, F(Y0) on expanded saturated profiles, and F(Y0) on expanded unsaturated profiles. Outside retained h the unused target hinge is nonnegative.

**Bank verification.** To realize a target first-rare profile e>1, require exact valuation of e and forbid all OTHER rare markers of value <=e. For e=1 forbid all markers <=N^(1/3). A marker is p if its first-power p was placed in E, and p² for every external prime (including regular and low-price bases). The sum of reciprocal markers is <=mu(E)+O(1/U)=o(1). We may impose these stronger exclusions even on insignificant target powers: if another actual rare atom has value <=cutoff, its marker is <=that value and would divide the number. Markers with bases already specified by exact atoms are omitted from the extra forbidden list; those bases cannot give a second actual atom. If we specify a regular prime q as well, it has exact valuation 1. Its possible marker p² is already excluded by the exact valuation condition. Thus after division by he or heq, all extra forbidden markers are coprime to the divisor. For every bank used below their values are <=the quotient length. Equations (6)–(8) give a lower count (1-o)HV_U for each such bank when H>=P0. Source actual multiplicities are at most the canonical U-rough count, ignoring markers, so they are <=(1+o)HV_U. These comparisons hold uniformly; the stronger target prohibitions need not be satisfied by every source cofactor, because comparison is to the entire rough upper count, not an asserted equality of those sets.

**Large rare source e.** Let d be the product of its retained regular primes and p1 their largest. It is nonempty since s_h<1 and w(e)<=1. Because s_h+regular load>1+delta/2, (16) excludes d/p1<=e: indeed d²/p1<=ed<=N/u0. Hence e²p1<ed<=N, e<sqrt N. For e>N^(1/3) we have p1<e. If there are >=2 regular factors their second largest is <=e, so (12) bounds their total W by 1+epsilon_M. For a singleton W<=1. Thus (Y(a)-2)_+<=(s_h+w(e)-1)_++epsilon_M. Charge this to the exact h,e bank with quotient N/e>=sqrt N>=P0, with no marker bans. Its actual source multiplicity compares by (6),(7). At any target b, writing c=1-s_h, the sum over large rare exact atom charges (w(e)-c)_+ is at most (sum large rare weights-c)_+<=Delta(b). The first inequality is the elementary superadditivity of (w-c)_+ for c>=0; the second uses Y0>=s_h and F(u+v)-F(u)=(v-(1-u)_+)_+. Therefore the whole large rare source class is paid by the actual Delta, up to o(n).

**Small rare source, saturated s'.** Let e<=N^(1/3), N_e=N/e, T_e=max(e,P0)<=sqrt(N_e) (for large M since N>=M^zeta and kappa→0). Compare the exact h,e bank and every h,e,q bank for regular primes q<=N_e/T_e. All quotients have length >=max(e,P0) so the marker conditions above are valid. On a source row at most one regular prime exceeds the cutoff and it costs <=1. Its excess (Y-2)_+ is at most s'-1 plus all the included regular prices. On the corresponding target first-rare profile the actual F(Y0) is at least that same expression; exact regular roots are credited once per base. Multiplying bank capacities by those prices and using disjoint first-rare profiles pays this class. The source total charge is O(n): (12) implies regular load<=2+epsilon_M by deleting its second largest (and the remaining tuple's second maximum is no larger than the removed one); s_h<1 and w(e)<=1. Thus Y<=4+o(1), and relative errors sum to o(n).

**No rare or small rare source, unsaturated s'.** Use e=1 if absent. There are at least two regular primes q1>q2>..., since Y>2+delta/2 and s'<1. Deleting the second largest leaves W-z_(q2)<=1+epsilon_M by (12) (a singleton remainder is immediate). So pay (s'+z_(q2)-1)_+. The bank h,e,q2 with exact regular atom q2 has quotient
\[
 N/(e q_2)\ge\sqrt{N/e}\ge N^{1/3}\ge P_0 .
\]
All required small rare markers have values <=this quotient. For each label h,e,q2 count its full actual source multiplicity, regardless of the number and powers of all omitted cofactors. By the bank verification, target capacity is >=(1-o) times that demand. On any target of its first-rare profile, with c'=1-s'>0,
\[
 \sum_{\substack{q\text{ actual regular}\\q|b}}(z_q-c')_+
 \le(\sum_{\substack{q\text{ actual regular}\\q|b}}z_q-c')_+
 \le F(Y_0(b)).
\]
Thus overlapping singleton banks do not double spend the hinge, even with arbitrarily many target factors. Their summed capacity pays the third class, up to o(n).

These three expenditures are bounded by the three disjoint pointwise penalty resources, summing to P_unsat(Y)<=P_unsat(Z). All removed rows have aggregate full price o_delta(n), insignificant external source weight is o_delta(1) on each remaining overloaded row, and other unsaturated rows have excess <=delta. We obtain
\[
 \sum_{a:s_h<1}Z(a)-P_{\rm unsat}(Z)
 \le2|A_{\rm unsat}|+\delta n+o_\delta(n).
\]
Add (9), let M→infinity first and delta→0 second. With (3) this proves the claimed original dual inequality under the adaptive range, including all t<=.30L with the lower condition. Neither a fixed significant-rank reduction nor a new assertion about the old root-deficit integral is needed.

## 10. Integer product covering and overlap with independent sparse result

For t<=L/4, n>=M^3/4. Peel source rows containing p>4n; such a p is unique on its row and has exponent one. If the remainder n0 has positive limiting proportion of n, its t0=t+O(1) satisfies the just-proved dual range t0<=.30L, with the original M. If n0=o(n), use the known universal linear cover bound on the remainder. A subsequence argument covers arbitrary n0/n.

For the remaining source use the unit-cost slack LP with one constraint per prime base p<=4n:
min sum u_b+sum s_p subject to sum_b v_p(b)u_b+s_p>=sum_A0 v_p(a), 0<=u_b<=1, s_p>=0. Its dual is exactly Phi_A0(X) with 0<=z_p<=1. Thus its optimum is <=2n0+o(n). A basic optimum has at most pi(4n)=o(n) strictly fractional u_b, by the nullspace argument, and rounding them up costs at most this many. Fill any remaining integer valuation deficit at prime p using at most floor(s_p) fresh multiples of p; full interval capacity guarantees feasibility. This produces a cover within the LP cost plus o(n). Restore each peeled row a=p h' using one fresh multiple of h' (there are at least p>4n choices; the interim budget is <3n for large n), and if required one fresh multiple of p, available by total capacity. Thus tau<=2n+o(n). This concerns ordinary product cover, not a new proof of level cover.

Denis's [TRIPLE_TRANSFER.md](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/sparse_threshold_2026_11_26/TRIPLE_TRANSFER.md) and [STATUS.md](https://github.com/DenisUkranian/erdos-708-research/blob/main/STATUS.md) state a written H<=2n+O(n^(1-c)) theorem for M>=n^(10000/8201), equivalently n<=M^.8201. Our new bound applies to n>=M^.75 with t/(log D)^2→infinity. The two domains overlap, rather than merely meeting at an unproved boundary. The independent theorem has not been independently audited in full in this run.

For clarity the logical implication from the independent constructive theorem is weak duality, not equality of the two covering problems: level coverage implies ordinary product coverage by summing all level counts. For any ordinary cover C subset I, sum_A X<=sum_C X, hence
\[
 \Phi_A(X)\le\sum_{b\in C}X(b)-\sum_{b\in I}F(X(b))
 \le\sum_{b\in C}\min(X(b),1)\le|C|.
\]
Consequently, CONDITIONAL on the cited independent sparse theorem, both the ordinary integer and original capped-price dual estimates hold for every sequence with t/(log D)^2→infinity, including arbitrarily sparse polynomial and larger M regimes. No uncovered intermediate sparsity gap remains in this combination. We do not assume the converse implication from dual bound to level coverage. The independent dense theorem in [DENSITY_THRESHOLD.md](https://github.com/DenisUkranian/erdos-708-research/blob/main/research/density_and_gluing_2026_11_26/DENSITY_THRESHOLD.md) is reported to give ordinary cover <=2n at n/M>=.3920; weak duality supplies the same dual bound in that separate range, conditional on its proof.

## 11. Dense obstruction and the actual remaining problem

It is not valid to extend (12) to all positive witnesses at constant density. Here is a rigorous counterexample to that approach. Fix any 0<rho<1, take a fixed band of prime exponents [a,b] inside (0,1/3) with log(b/a)<rho/2 and a<b. Give every prime in [M^a,M^b] price one, all others zero, and take the centered interval I=J. The union of all multiples of these primes in J has size at most M sum 1/p=(log(b/a)+o(1))M<rho M. Choose A of floor(rho M) rows containing this whole union (adding M if required by the max convention does not cause a problem for large M). Then every row with X>0 belongs to A. Therefore Phi_A(X)=#(v in J:X(v)>0)>0, exactly. By Mertens the band has reciprocal mass bounded below by a positive constant; removing any rare exceptional set of o(1) reciprocal mass still leaves primes p in the band. The sequence p,p satisfies p³<=M and has price sum 2. This contradicts any proposed universally necessary regular second-maximum inequality with error o(1) at such density. The same example works for the capped load Z. It is NOT a fixed-gap counterexample to the desired theorem; in fact the centered witness is bounded by n. It shows that a new dense proof must exploit the amount of the actual objective, not positivity alone.

For the near-dense sequences t→infinity so slowly that t/(log D)^2 fails to diverge, our pool contradiction and low-price pruning estimates have not been proved uniformly. The dense obstruction above only concerns bounded t and does not prove impossibility for slowly diverging t. The adaptive proof still requires the lower restriction in (1). In particular the entire interval of fixed densities below .3920, and appropriate slowly diverging deficits, are not covered by the results established here. The residual global problem is now the dense/near-dense side, subject to review of the independent sparse theorem; stage four and the universal asymptotic remain open. We have no proof eliminating this last range, and no claim of literary priority.

## 12. Verification and status

Wolfram Language returned six True values for exact real-algebraic checks: capped atom range, hinge identity, singleton superadditivity, large rare geometry, the Rankin exponent margin .32>.25, and overlap .1799<.25. These checks are supplementary only, not an asymptotic or formal proof. See ../../code/wolfram/verify_708_capped_atoms.wl and ../../results/capped_atoms_output.txt. No finite g(9),g(10) calculations or writes to the independent repository.

| Claim | Status |
|---|---|
| Exact cap reduction (3) | Proved directly |
| Uniform dual range (1), and t<=.30L for dual alone | Written analytic proof using standard sieve |
| Ordinary integer range (1) | LP and repair proof |
| No intermediate sparsity gap after gluing to Denis | Conditional on the cited independent sparse theorem |
| Dense second-maximum obstruction | Proved; not a counterexample to coefficient two |
| All dense and slowly diverging deficit regimes | OPEN |
| Universal dual and universal g(n)<=(2+o(1))n | OPEN |
