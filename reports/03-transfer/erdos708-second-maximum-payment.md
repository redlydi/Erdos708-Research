# Second-maximum payment and the logarithmically sparse coefficient two

30 November 2026.

**Result:** the outstanding transfer (21) of [significant-rank separation](erdos708-significant-rank-separation.md), §10.3, is proved for the surviving class required by that reduction. Consequently the third stage, in its stated logarithmically sparse range, is closed by a written analytic argument using the explicitly cited preceding theorems. The ordinary integer product-cover bound in that range follows. This is not a proof of the universal coefficient across all densities. Independent review of the full chain and Lean verification are pending.

## 1. Statement and precise dependencies

Put L=log M, D=log L, ell=log D, U=exp(L/(D² ell)), kappa=ell^-2, P0=M^(kappa/4), H*=U^(200 ell). Let J=[1,M] intersect Z and I=(x,x+M] intersect Z, x>=0 integral, A subset J, |A|=n, and

\[
 M/L^{K_2}\le n\le M/L^{K_1},\qquad 0<K_1\le K_2<\infty
\]

with fixed exponents. The max A may be <=M, not necessarily M. Prices 0<=z_p<=1 for p<=M define X(v)=sum z_p v_p(v), F(t)=(t-1)_+, P_I(X)=sum_I F(X), Phi_A(X)=sum_A X-P_I(X). All estimates are uniform in A, x and prices for fixed parameters.

We may restrict to Phi_A(X)>=0. Use these previously written analytic results as inputs:

* [logarithmic template transfer](erdos708-logarithmic-template-transfer.md), (3)-(4): S={p>U:z_p>kappa} is partitioned into rare E and regular G, with mu(E)=sum_{p in E}1/p=O(D^-4 ell^4). Its Lemma 5 supplies the relative sparse extra-sieve estimate for windows of length H>=P0 and forbidden external primes <=H of total reciprocal mass o(1). Its Theorem 8, (18), pays the saturated U-profiles, s_h>=1, using their own actual penalty only.
* [rooted short-bank transfer](erdos708-rooted-short-bank-transfer.md), Theorem 3, (9): uniformly for ordered regular primes p1<=...<=pm (m>=2, repetitions allowed), if (product p_i) p_(m-1)<=M, then sum z_(p_i)<=1+epsilon_M, where epsilon_M=o(1). We use precisely this second-maximum version.
* [significant-rank separation](erdos708-significant-rank-separation.md), §§1,3–6: for each fixed positive overload margin, after deleting source rows of total full price o(n), an unsaturated overloaded row is externally squarefree, has h<=M^(1/sqrt D), has at most one rare significant prime, and has a low-price external product u0>=U^c0. Here h is the exact U-smooth part, s_h=X(h), and u0 is the product of its primes outside U not in S. Theorem 5 in §5 excludes, at cost o(n) in full source price for every fixed sigma>0, rows with a rare prime e and a nonempty regular anchor d with root p|d for which s_h+sum_{q|d}z_q>=1+sigma and d²/p<=M/(h U^c0).
* Theorem 6 in §10.2 of the same report gives the fixed significant-rank reduction, with beta=R^-2, lost total source price O_delta(nR^-8)+o_delta(n), and X-Y<=3/R+o_delta(1) on retained rows. The current proof does not need an upper bound on the total number of external factors of these rows.

These dependencies are essential to the present claim. This report proves the missing transfer rather than asserting that all preceding reports have been independently audited. The previous rank, sieve and rare-factor proofs remain in the cited files.

For fixed beta=R^-2 and sufficiently large M, beta>kappa. Write E'=E intersect {z_p>beta}, G'=G intersect {z_p>beta}, and

\[
 Y(v)=s_{h(v)}+\sum_{p\in E'\cup G'}z_p v_p(v),\qquad
 h(v)=\prod_{p\le U}p^{v_p(v)}.
\]

This is precisely the truncated load of (21). The source class T is a subset of the surviving rows in §10.3, with s_h<1 and at most R retained external significant primes. We prove the desired comparison for any such T, allowing arbitrary multiplicities of retained divisors caused by omitted low-price and zero-price cofactors:

\[
 \boxed{\sum_{a\in T}(Y(a)-2)_+\le P_{\rm unsat}(Y)+o(n).} \tag{A}
\]
Here P_unsat(Y)=sum over b in I with s_(h(b))<1 of F(Y(b)). We do not assert (A) for a larger class in which the previously established one-rare and rare-complement exclusions are not imposed or paid for.

## 2. Three resources from a single actual hinge

Fix an exact small profile h with s=s_h<1 and put N=M/h. Profiles with source rows are moderate, N>=M^(1-1/sqrt D). Split the retained rare set at the profile-dependent threshold

\[
 E_h^{\rm sm}=\{e\in E':e\le N^{1/3}\},\qquad
 E_h^{\rm lg}=E'\setminus E_h^{\rm sm}.
\]

For numbers v with this exact profile (including target numbers much larger than M), set

\[
 Y_0(v)=s+\sum_{p\in G'}z_pv_p(v)
                  +\sum_{e\in E_h^{\rm sm}}z_ev_e(v),\qquad
 \Delta(v)=F(Y(v))-F(Y_0(v)).
\]

Both quantities are nonnegative where appropriate; Y0 need not be a global additive function because the cutoff depends on h. This is a pointwise decomposition of the actual hinge, not an extra LP or independent lower bound.

On the target, classify further by the smallest distinct prime e of E_h^sm dividing the number, or by e=1 if there is none. Call this the first-rare profile (h,e), with base price s'=s+z_e for e>1 and s'=s for e=1. The target profiles are pairwise disjoint, even when a target number has many rare primes and high powers. Partition F(Y0) into the part with s'>=1 and that with s'<1. We shall pay the three source classes respectively from:

1. the increment Delta (large rare source primes);
2. F(Y0) on first-rare profiles with s'>=1 (small rare saturated source);
3. F(Y0) on first-rare profiles with s'<1 (zero rare and small rare unsaturated source).

The sum of these three target resources is exactly P_unsat(Y), over unsaturated original h. Unused profiles and unused capacity have nonnegative penalty. In particular, there is no sum of two independent lower bounds on the same full penalty.

Throughout we first fix eta>0 and ignore source rows of Y<=2+eta, whose excess is <=eta n. For the remaining rows X>=Y>2+eta. All preceding exclusions are applied at a fixed margin, so their total full price is o_eta(n). At the end eta tends to zero. For the actual class from §10.2 one can instead use a fixed eta=delta/2 after taking R sufficiently large.

## 3. A relative count for the banks actually used

Let V_U=product_{p<=U}(1-1/p). The earlier relative sieve (11) and Lemma 5 give, uniformly over a real half-open positive interval K of length H>=P0 and a set B of external primes <=H of reciprocal mass o(1),

\[
 \#\{v\in K: p\nmid v\ (p\le U),\ r\nmid v\ (r\in B)\}
             =(1+o(1))H V_U. \tag{B}
\]

Here P0>=H* for large M. To recall the uniformity of the extra-sieve step, long quotients H/r>=H* have total removed count O(HV_U mu(B)); short quotients with 1<=H/r<H* are counted in dyadic bands using the upper rough sieve and Chebyshev. Their total relative cost is O(D log U/log H) up to the additional O(log H*/log H) term, both o(1) for H>=P0. No primes r>H are forbidden in any use of (B). This is the crucial distinction from the disproved comparison of arbitrary short stopping banks.

For fixed h and a small first rare e>1, the target bank for the profile requires h exactly, e|b and no smaller prime of E_h^sm. If a regular prime p is specified, also require p|b. After dividing by he (or hep), these conditions are exactly U-roughness and avoidance of a subset of E' consisting of primes <e. The U-rough condition is equivalent to the exact small profile because the divided external factors are coprime to h. For e=1, requiring no small rare prime means forbidding all of E_h^sm, which are <=N^(1/3). All the banks below have sufficient quotient length for these prohibitions. On the canonical source we may ignore extra prohibitions for an upper bound. Thus if the quotient H>=P0 and the prohibited rare primes are <=H, then the target bank has size at least (1-o(1)) times the number of assigned source rows. All error terms are uniform and no number of banks multiplies the relative error: we sum errors times actual assigned demand, not total possible banks.

## 4. Large rare primes paid by the increment alone

For a surviving row containing its unique retained rare prime e, let d be the squarefree product of all its retained regular primes and p1 their largest. Since Y>2+eta and z_e<=1, d is nonempty and

\[
 s+\sum_{p|d}z_p>1+\eta.
\]

If d/p1<=e, then d²/p1<=ed<=N/u0<=N/U^c0. Here u0 is the original low-price product from §1, disjoint from the retained factors. Theorem 5 of the previous report applies with sigma=eta/2 and excludes these rows at total full-price cost o_eta(n). Thus on the remaining one-rare rows

\[
 d/p_1>e,\qquad e^2p_1<ed\le N,\qquad e<\sqrt N. \tag{C}
\]

If e>N^(1/3), (C) implies p1<e. For d containing at least two primes, d times its second largest prime is <=de<=N<=M; the second-maximum group bound therefore gives regular load W<=1+epsilon_M. For one regular prime the same bound is immediate (indeed (C) precludes that case). It follows that on this class

\[
 (Y(a)-2)_+\le (s+z_e-1)_++\epsilon_M. \tag{D}
\]

This is an actual bound on each assigned source excess, not an estimate of unconditional rare mass.

For fixed h,e let m(h,e) be the number of assigned rows. It is at most R_U(J/(he)). The target bank C(h,e) consists of exact profile h and divisibility by e, with no additional rare prohibitions. Its size is R_U(I/(he)); because N/e>=sqrt N>=P0 by (C), the relative sieve gives |C(h,e)| >= (1-o(1))m(h,e).

Set c=1-s>=0. On each target number b of this h,

\[
 \Delta(b)\ge\left(\sum_{\substack{e\in E_h^{\rm lg}\\e|b}}z_e-c\right)_+
             \ge\sum_{\substack{e\in E_h^{\rm lg}\\e|b}}(z_e-c)_+. \tag{E}
\]
Indeed F(u+v)-F(u)=(v-(1-u)_+)_+ for u,v>=0, and u=Y0(b)>=s; repeated powers only increase v. For any nonnegative numbers t_i and c>=0, sum (t_i-c)_+ <= (sum t_i-c)_+: if k>=1 positive terms, their sum is sum_active t_i-kc<=sum_all t_i-c; if k=0 the conclusion is trivial.

Multiply the bank counts by (z_e-c)_+, sum and use (E). The aggregate source demand is <=n before the o(1) errors, so by (D),

\[
 \sum_{\rm large\ rare\ source}(Y(a)-2)_+
                  \le \sum_{b:s_h<1}\Delta(b)+o_\eta(n). \tag{F}
\]

No ban on the large rare primes on other target banks is needed: their marginal penalty was separated at the outset.

## 5. Small rare and saturated expanded profiles

Consider a source h,e with e in E_h^sm, s'=s+z_e>=1. Let N_e=N/e and T_e=max(e,P0). For moderate h and e<=N^(1/3), N_e>=N^(2/3), T_e<=sqrt(N_e) for large M. The target first-rare bank has quotient N_e and forbids only smaller rare primes, so (B) applies.

For every regular p<=N_e/T_e, the corresponding target bank with p included has quotient length N_e/p>=T_e>=max(e,P0), hence also obeys (B). Let m(h,e) and m(h,e,p) count the actual source rows in this class, respectively all of them and those divisible by p. They are bounded by the corresponding canonical U-rough counts after dividing by he or hep, and so

\[
 |C(h,e)|\ge(1-o(1))m(h,e),\qquad
 |C(h,e,p)|\ge(1-o(1))m(h,e,p).
\]

A canonical row has at most one regular prime p>N_e/T_e>=sqrt(N_e), and each external exponent is one. The price of this omitted prime is <=1. Consequently

\[
 (Y(a)-2)_+\le s'-1+
                 \sum_{\substack{p\in G',\ p|a\\p\le N_e/T_e}}z_p. \tag{G}
\]
On a target with this first-rare profile, Y0 includes the base s' and all regular prices with any further nonnegative charges. Thus

\[
 F(Y_0(b))\ge s'-1+
                 \sum_{\substack{p\in G',\ p|b\\p\le N_e/T_e}}z_p.
\]

The right side is an actual pointwise capacity bound, despite overlaps of p-banks. Sum it using the previous multiplicity comparisons and (G). Total source charge is O_R(n), so the relative errors are o_R(n). First-rare profiles are disjoint. This gives

\[
 \sum_{\rm small\ rare,\ s'\ge1\ source}(Y(a)-2)_+
 \le\sum_{\substack{b:s_h<1\\ \text{first-rare }s'\ge1}}F(Y_0(b))+o_\eta(n). \tag{H}
\]

No restriction is imposed on other large rare primes or on larger small rare primes dividing target numbers. Their presence can only increase the relevant hinge, and the definition by the first small rare prime is unique.

## 6. The decisive second-maximum payment: all unsaturated expanded profiles

The remaining source rows have no retained rare prime (e=1) or one small rare prime e<=N^(1/3), and base s'<1. Put c'=1-s'>0. List their regular significant primes in decreasing numerical size q1>q2>...>qm. Since Y(a)=s'+W>2+eta, W>1, so m>=2. Here W=sum_j z_(q_j); external factors are squarefree. Remove the SECOND largest prime q2, not the largest.

If m=2, the remaining regular price is <=1. If m>=3, the second largest prime of the remaining list is q3<=q2. Therefore

\[
 \left(\prod_{j\ne2}q_j\right)q_3
       \le \prod_j q_j\le M.
\]
The second-maximum theorem (9) applies to that remaining regular list, with uniform error epsilon_M:

\[
 \boxed{W-z_{q_2}\le1+\epsilon_M.} \tag{I}
\]

This gives the exact singleton charge

\[
 (Y(a)-2)_+\le (s'+z_{q_2}-1)_++\epsilon_M
                 =(z_{q_2}-c')_++\epsilon_M. \tag{J}
\]

Assign each row to its one label (h,e,q2). Count repeated labels with their **full multiplicity** m(h,e,q), not once per label. There is no assumption about the number or product of the omitted low-price cofactors beyond the earlier surviving-class conditions.

Since h e q1 q2<=a<=M (using e=1 if absent), q2<=sqrt(N/e), and the quotient length for label q2 is

\[
 H=N/(e q_2)\ge\sqrt{N/e}\ge N^{1/3}. \tag{K}
\]
This holds also for e=1. Thus H>=P0 for moderate h, and H is at least EVERY small rare prime allowed by the profile-dependent cutoff. Define the target bank C(h,e,q) by the exact U-profile h, the first small rare profile e, and q|b. For e=1, forbid all E_h^sm; for e>1, forbid the primes of that set smaller than e. They all lie below H and have total mass <=mu(E)=o(1). Therefore (B) yields

\[
 |C(h,e,q)|\ge(1-o(1))m(h,e,q).
\]

For any target b of this first-rare profile with s'<1, the sum of all distinct label charges at b is bounded by

\[
 \sum_{\substack{q\in G'\\q|b}}(z_q-c')_+
 \le\left(\sum_{\substack{q\in G'\\q|b}}z_q-c'\right)_+
 \le F(Y_0(b)). \tag{L}
\]
The first inequality is the elementary inequality proved after (E); the second follows from nonnegative extra loads and Y0(b)>=s'+sum_{q|b}z_q. Hence a target can be in arbitrarily many singleton banks: its paid price is still bounded by its actual hinge. Multiply the uniform relative bank comparisons by the singleton charges, sum (L), and use (J). Each assigned source charge is <=1, so the relative error costs o(n). Summing over disjoint expanded profiles proves

\[
 \sum_{\rm zero\ rare\ or\ small\ rare,\ s'<1\ source}(Y(a)-2)_+
 \le\sum_{\substack{b:s_h<1\\ \text{first-rare }s'<1}}F(Y_0(b))+o_\eta(n). \tag{M}
\]

**Why the earlier short-bank obstruction does not apply.** No stopping prefix, exclusion of significant regular primes, or exact relative comparison of the earlier short banks is involved. We keep the largest factor outside the paid singleton, ensuring (K). The penalty allocated to a label is its excess over the base deficit, not its full price. Inequality (L) makes the overlap linear and safe. This is a new global payment, not a claim that the earlier bad-root integral itself vanishes.

## 7. Conclusion of the third stage

The right sides of (F), (H), (M) are the three resources of §2. Their sum is P_unsat(Y), not three copies of it. Including the small-overload rows of excess <=eta n and the discarded o_eta(n) full-price rows gives

\[
 \sum_{a\in T}(Y(a)-2)_+\le P_{\rm unsat}(Y)+\eta n+o_{\eta,R}(n).
\]
First M→∞ with eta,R fixed and then eta→0 gives (A), i.e. (21) for the surviving source class. For a class separated from Y=2 the intermediate eta n term is unnecessary.

**Theorem.** Using the preceding analytic reductions identified in §1, for each fixed pair of density exponents 0<K1<=K2,

\[
 \boxed{\Phi_A(X)\le2n+o_{K_1,K_2}(n)}
       \qquad (M/L^{K_2}\le n\le M/L^{K_1}), \tag{N}
\]
uniformly in the shift, source and all price vectors 0<=z_p<=1.

Proof. Negative witnesses are trivial. Fix delta>0; nonoverloaded unsaturated rows X<=2+delta contribute excess at most delta n. Apply Theorem 6 of the previous report with fixed sufficiently large R, paying O_delta(nR^-8)+o_delta(n) full price of exceptional rows and 3n/R+o_delta(n) for truncating the remaining overloaded rows. Use (A) on those remaining rows. Since Y<=X, P_unsat(Y)<=P_unsat(X). Separately, the preceding saturation theorem (18) bounds the original saturated source contribution by 2 times its size plus the actual P_sat(X)+o(n). These are disjoint target profile penalties. Thus

\[
 \Phi_A(X)\le2n+\big(\delta+3/R+O_\delta(R^{-8})\big)n+o_{\delta,R}(n).
\]

First M→∞, then R→∞, then delta→0, in that order. This proves (N). It is a written implication from prior theorems, not a numerical inference. The same argument could use the original kappa cutoff if all the relative errors are kept quantitative; the stated proof follows the requested fixed-rank reduction. Since the earlier equation (20) is algebraically equivalent to (N), its full logarithmic-range assertion follows as well. The separate stronger statement about the original root-deficit integral is not needed or claimed.

## 8. Ordinary integer product covering in the logarithmic range

For completeness we carry out the previously conditional integer step. Let tau(A,I) be the least number of distinct target positions whose product is divisible by product A. The whole positive interval I meets every source prime valuation requirement, since for each j it has at least floor(M/p^j) multiples of p^j, at least as many as A. If I includes zero, the ordinary covering problem is immediate; if it is entirely negative use absolute values and reflection. We prove the positive-interval case.

Peel every source row containing a prime p>4n. Since n>=M/L^K2, p>sqrt M for all large M; each such row has a unique such prime, of exponent one, and is p h' with h'<=M/p. Denote the retained source by A0, n0=|A0|. If n0=o(n), the previously known universal linear bound (e.g. g(m)<=12m) gives a cover of cost o(n): one can first use any subinterval of I of length max A0 when A0 nonempty. Otherwise along any subsequence with n0/n bounded below by a positive constant the retained source satisfies the logarithmic-range assumptions after enlarging K2 slightly, with the ORIGINAL M as interval length. This subsequence argument gives an o(n) error uniformly: if a fixed-gap failure existed, pass to a subsequence on which n0/n has a limit in [0,1], and apply the appropriate case.

Consider the following auxiliary slack LP for the retained source:
\[
 \min\sum_{b\in I}u_b+\sum_{p\le4n}s_p,\quad
 0\le u_b\le1,\ s_p\ge0,\quad
 \sum_b v_p(b)u_b+s_p\ge\sum_{a\in A_0}v_p(a).
\]
Use just primes actually dividing A0. Its dual maximum is exactly max Phi_A0(X) over 0<=z_p<=1: the slack cost imposes the upper price bound, and eliminating the dual variables for u_b<=1 gives F(X(b)). By (N) its optimum is <=2n0+o(n).

At a basic optimal solution at most k=pi(4n)=o(n) coordinates u_b are strictly between 0 and 1. This follows because more than k fractional u coordinates would have a nonzero variation in the nullspace of the k resource constraints, preserving all bounds for sufficiently small positive and negative perturbations and contradicting extremality. Round these up, at extra cost <=k. For each prime any remaining valuation deficit is an integer <=s_p. Using fresh positions of positive p-valuation, at most floor(s_p) additional positions suffice (if fewer are available take all of them; total interval capacity guarantees the deficit is covered). Previously filled constraints stay filled. Thus A0 is covered at cost <=2n0+o(n).

Restore the peeled rows in any order. For a=p h', the full interval has at least floor(M/h')>=p>4n multiples of h'; choose a fresh one, since throughout the restoration the budget is at most 2n+o(n)+1<3n for large n. Then if needed add one fresh multiple of p. It exists: all previous obligations plus this new row are part of the full original requirement, and total interval capacity dominates it. The cofactor has no such large p, and the new p obligation is a single unit. At most two fresh positions per peeled row are used. Consequently

\[
 \boxed{\tau(A,I)\le2n+o(n)}
      \quad\text{in the fixed logarithmically sparse range}. \tag{O}
\]

The LP proof is for ordinary products, not a separate new level-cover theorem. It uses the same M, so there is no loss when max A0 decreases. No computational enumeration of finite g(9),g(10) is involved.

## 9. Scope, other density regimes, and checks

The proof of (N) requires the quantitative rarity and group constraints established when n/M<=L^-K1. The preceding moment, rank and sieve inputs also assume n>=M/L^K2 for fixed K2. Thus neither the constant-density region nor sequences with log(M/n)/log log M tending to zero or infinity follow from this proof. In particular, the order of limits in §7 cannot be used to let K1 or K2 vary without additional uniform estimates.

The independent repository [STATUS](https://github.com/DenisUkranian/erdos-708-research/blob/main/STATUS.md) reports a written eventual H<=2n+O(n^(1-c)) theorem when M>=n^(10000/8201), and a dense exact cover at n/M>=0.3920. Those are separate claimed written results, not independently audited here. They leave additional ranges outside (O). The new proof differs from its bounded-rank and pruned-reservation constructions: we transfer full multiplicities to one singleton bank per row, and use a pointwise excess-price inequality instead of a collision bound or disjoint integral representative assignment. Its repository was accessed read-only.

A possible next route is to adapt the original rare-pool construction and anchor exclusions to the actual density parameter log(M/n), with new control of smooth-core and rank tails, or replace the regular group inequality at nonvanishing density. No universal statement for those remaining regimes has been proved here. The unrestricted g(n)<=(2+o(1))n is still open in this project.

Wolfram Language was used for exact real-algebraic checks of the singleton capacity inequality, source charge bound, large-rare geometry, and quotient-length inequalities. All four returned True. Other finite algebraic checks included the two-largest singleton budget and marginal hinge inequalities. These checks do not certify the asymptotic sieve or the earlier dependencies. The proof above supplies the analytic transfer. There has been no independent full audit or Lean formalization, and no claim of priority relative to the literature.

| Result | Status |
|---|---|
| (A), requested (21) on the surviving class | Analytic proof, using stated earlier results |
| (N), arbitrary price vectors and all shifts in fixed logarithmic range | Deduced with the stated prior dependencies |
| (O), ordinary integer product covering in that range | Deduced from (N) and LP rounding/repair |
| Third stage as defined in §10.3 of previous report | Closed within its stated range, subject to review of the full proof chain |
| Original root-deficit integral itself | Not needed; not proved vanishing |
| All other densities and universal coefficient two | Open |

Code and recorded checks: ../../code/wolfram/verify_708_second_maximum_payment.wl and ../../results/second_maximum_payment_output.txt. Prior reports are preserved. The previous open status labels are historical and superseded only for the specified logarithmic range. The independent project was not modified.
