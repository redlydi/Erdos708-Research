# Exact significant-prefix transfer without replacement losses

30 November 2026. Partial result; stage three remains open.

## 1. Setting and dependencies

Use the notation of [logarithmic-template-transfer](erdos708-logarithmic-template-transfer.md), including §11. Let L=log M, D=log L, U=exp(L/(D² log D)), κ=(log D)^(-2), H*=U^(200 log D). Assume M/L^K₂ ≤ n ≤ M/L^K₁, with fixed positive K₁≤K₂, and Φ_A(X)≥0. Write P=P_I(X). The earlier moment bound gives P=O(nD). We use the rough-number estimate (11) of that report, with the quantitative error O(D^(-90)) supplied by its two-stage Bonferroni proof. The earlier large-rank theorem is used only in the corollary below. No assumption on reciprocal mass of the intermediate support is made.

Let S={p>U:z_p>κ}. By (3) of the earlier report, the part of S below P₀=M^(κ/4) has negligible reciprocal mass. Mertens' estimate therefore gives μ(S)≤log(4/κ)+O(1)=O(log log D). This is not an estimate of source load.

## 2. Relative bank estimate

Set k=ceil(100 log D). Let h be an exact U-smooth profile and d a squarefree product of primes from S. Put Q=max prime divisor of d, with Q=1 if d=1, and H=M/(hd). Suppose H≥H*² Q^(2k+2). Define the bank on an interval K of length M to consist of numbers with exact profile h and whose first ω(d) distinct S-primes, in increasing order, are exactly the divisors of d.

Uniformly on J and I the bank size is

    (1+O(D^(-20))) H V_U ∏_{p∈S, p≤Q, p∤d}(1-1/p).

Proof: divide by hd. Exclude primes ≤U and the set F={p∈S:p≤Q,p∤d}. The latter is coprime to hd. Apply consecutive even and odd Bonferroni truncations of orders k and k+1 (or k-1 and k, according to parity). Every modulus r in these sums is ≤Q^(k+1), so the quotient interval has length ≥H*. Apply the quantitative rough-number estimate on each quotient. The total absolute propagated error is O(D^(-90) H V_U exp(μ(S))). The independent-model truncation error is at most H V_U μ(S)^k/k!, or the adjacent order; this is O(D^(-50) H V_U) by k=ceil(100 log D) and μ(S)=O(log log D). The Euler product for F is ≥exp(-2μ(S)) since all its primes exceed U. Dividing errors by this product gives the claimed relative error. No restrictions are imposed on target primes larger than Q or on target valuations of d. In particular the estimate is uniform in the shift.

## 3. Layer-cake antichain transfer

For a source a with squarefree external factors, let h=h(a). Delete its largest external prime q, if any, and ignore all external primes with prices ≤κ. Let d_a be the product of remaining S-primes. Call a long-prefix row if

    M/(h d_a) ≥ H*² (max prime divisor of d_a)^(2k+2),

using max=1 for the empty product. Suppose G is any set of long-prefix rows with s_h<1 and at most R=ceil(C log D) external primes, where C is fixed. Let P_unsat be the actual target hinge restricted to profiles s_h<1. Then

    Σ_{a∈G}(X(a)-2)_+ ≤ P_unsat + o(n).                 (A)

Proof. Write η=κ R=o(1). For a∈G with X(a)>2+η+t, t≥0, the sum of the profile price and the prices in d_a exceeds 1+t: deleting q costs at most one, and ignoring all other low prices costs at most η. In the ordered S-prime sequence of a choose the shortest prefix d crossing 1+t when added to s_h. It exists inside d_a. Since s_h<1 it is nonempty. Every such prefix inherits the long-prefix inequality: its product and largest prime are no larger than those of d_a. For fixed t and h the distinct selected prefixes form an antichain in the tree of ordered prime sequences. Indeed a proper prefix already crossing the threshold would contradict minimality of the longer one. Thus the corresponding exact banks are pairwise disjoint on BOTH intervals, even if target numbers have unbounded rank. Banks for different h are also disjoint.

Each counted source belongs to its selected bank on J. Every target in the corresponding bank on I has X(b)>1+t by nonnegative prices. By §2 the sum of source counts is at most (1+O(D^(-20))) times the number of unsaturated target positions with X(b)>1+t. Integrate over t≥0, using the finite layer-cake identity, to get

    Σ_G (X(a)-2-η)_+ ≤ (1+O(D^(-20))) P_unsat.

Adding η|G| and using P_unsat≤P=O(nD) proves (A). The integration is essential: it spends each actual hinge only once, not once per source prefix or threshold. No replacement pools, factorial losses, or bounds on the number of distinct source prefixes are used.

## 4. Conditional full coefficient and precise residual

Use the saturated-profile estimate (18) from the earlier report, which spends only P_sat. For fixed δ>0, use the earlier large-rank theorem to discard overloaded rows X>2+δ with more than C_δ log D external primes, with total source price o(n). External squares likewise cost o(n). On the remaining unsaturated overloaded rows, apply (A) to the long-prefix class. On the other rows retain their actual positive excess. Summing the two disjoint target penalties yields

    Φ_A(X) ≤ 2n + δn + Σ_{a∈Bad_δ}(X(a)-2)_+ + o_δ(n),   (B)

where Bad_δ consists of unsaturated, externally squarefree, low-rank rows with X>2+δ failing the long-prefix condition. Thus if their excess is o(n) for each fixed δ, the full coefficient follows by δ→0. This is a sufficient condition, not a proof of its hypothesis.

In particular, the exponential replacement loss is eliminated for all long-prefix families, including rare and regular primes together. But the residual includes macroscopic prefixes and even intermediate primes of fixed positive logarithmic size: the exponent 2k+2 grows. The logarithmic-budget inequality (5) of the previous report does not imply the new length condition. For example, a formal prefix with one prime of size M^0.1 and h=1 has H=M^0.9, and fails the condition for large k. This is a counterexample to the implication between size conditions, not to the Erdős problem or a positive dual witness. No claim is made that all residual rows can be removed. The earlier two-deletion theorem applies to some of them, but not automatically to all.

## 5. Verification and status

Wolfram Resolve verified the elementary inequality s-1≥s+q-2 for 0≤q≤1 and s+q≥2. This is only a finite algebraic check of the deletion budget. The antichain and sieve proof is analytic. No Lean verification or independent review has been performed. The comparison with Denis's PRUNED_RESERVE.md is limited to its fixed-rank bank/congestion method: here disjointness is exact at each threshold, but only under a stronger quotient-length condition. His repository was not modified.

Equation (20), unrestricted Φ≤2n+o(n), and the universal integer covering remain open. No g(9) or g(10) computations were performed. The existing conditional integer reduction in §9 of the previous report is unchanged.
