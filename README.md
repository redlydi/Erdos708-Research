# Erdős–Surányi Problem #708

### Independent research in number theory and combinatorics

Research repository dedicated to [Erdős Problem #708](https://www.erdosproblems.com/708), focusing on asymptotic bounds, prime-power coverings, combinatorial methods, and computational verification.

> **Research status — November 2026**
>
> Several partial asymptotic results have been proposed. The universal coefficient $2$ remains unproved. New written arguments have not yet undergone independent mathematical or formal verification.

---

## 1. Main Problem

Let $A=\{a_1,\ldots,a_n\}\subseteq\{2,\ldots,M\}$ consist of $n$ distinct integers, where $M=\max A$. Let $I$ be an interval of $M$ consecutive positive integers.

A subset $B\subseteq I$ is **admissible** when

$$
\prod_{a\in A} a \mid \prod_{b\in B} b.
$$

Define $\tau(A,I)$ as the minimum size $|B|$ of an admissible subset, and set

$$
g(n)=\sup_{A,I}\tau(A,I).
$$

### Main research objective

Establish the universal asymptotic bound

$$
\boxed{g(n)\le (2+o(1))n.}
$$

**This is an open research objective, not a result established by this repository.**

---

## 2. Prime-Power Covering Framework

For an integer $q\ge2$ and a finite set $X$, define

$$
C_X(q)=\lvert\{a\in X:q\mid a\}\rvert.
$$

A subset $B\subseteq I$ is a **prime-power cover** of $A$ when

$$
C_B(p^j)\ge C_A(p^j)
$$

for every prime power $p^j\le M$.

Let $H(A,I)$ be the minimum size of a prime-power cover. Covering all prime-power levels implies product divisibility, hence

$$
\boxed{\tau(A,I)\le H(A,I).}
$$

A major research goal is to prove $H(A,I)\le2n+o(n)$ uniformly over all admissible $A$ and all shifts of $I$.

---

## 3. Main Research Results

The results below are **claims supported by written research reports**. They are not represented as externally verified theorems. All asymptotic statements refer to $n\to\infty$ with fixed auxiliary parameters.

### 3.1. Large-M asymptotic covering

For each fixed $\varepsilon>0$, the project proposes that some $c_\varepsilon>0$ satisfies

$$
M\ge n^{3/2+\varepsilon}\implies H(A,I)\le 2n+O_\varepsilon(n^{1-c_\varepsilon})
$$

uniformly over all families and interval shifts.

**Methods:** unitary decomposition of prime-power atoms, greedy divisor extraction, random injections, gcd-sum collision estimates, and repair of deficient levels.

**Report:** [Prime-power-level covering](reports/erdos708-power-level-cover%20%281%29.md)

### 3.2. Dense-interval bound

A separate argument proposes the existence of an absolute constant $c>0$ such that, for sufficiently large $n$,

$$
M\le(2+c)n\implies H(A,I)\le 2n
$$

for every shift.

**Methods:** near-saturated prime-power progressions, moment estimates, fractional coverings, and rounding. The argument does not provide an explicit numerical value of $c$.

**Report:** [Density and shifts](reports/erdos708-density-and-shifts%282%29.md)

### 3.3. Polynomially bounded shifts

For fixed $\varepsilon>0$ and $K\ge1$, with $I=(x,x+M]$, a proposed intermediate-range result assumes

$$
M\ge n^{1+\varepsilon},\qquad x+M\le M^K
$$

and concludes that, for some $\eta>0$,

$$
H(A,I)\le2n+O_{\varepsilon,K}(n^{1-\eta}).
$$

This does not handle arbitrary shifts.

**Report:** [Density and shifts](reports/erdos708-density-and-shifts%282%29.md)

### 3.4. Arithmetic certificates for large shifts

Define

$$
L_M=\mathrm{lcm}(1,2,\ldots,M).
$$

The latest investigation studies shifts $x$ for which a nonzero polynomial $F\in\mathbb{Z}[X]$ of bounded degree and polynomially bounded coefficients satisfies

$$
F(x)\equiv0\pmod{L_M}.
$$

Under the conditions specified in the report, the proposed result is

$$
H(A,I)\le2n+O(n^{1-\eta})
$$

for some $\eta>0$. These certificates apply to certain astronomically large shifts, but not every residue class.

**Report:** [Residue certificates and weighted stability](reports/erdos708-residue-certificates.md)

### 3.5. Weighted covering and stability

For weights $0\le w_p\le1$, put

$$
X_w(a)=\sum_p w_p v_p(a).
$$

The weighted dual functional is

$$
Q(A,I)=\max_{0\le w_p\le1}
\Bigg[\sum_{a\in A}X_w(a)-\sum_{b\in I}(X_w(b)-1)_+\Bigg].
$$

For $|A|\le M/2$ and $m=|A\setminus B|\ge1$, a proposed stability estimate states

$$
Q(A,I)\le Q(B,I)+C\,m\log(eM/m),
$$

where both sides use the same interval $I$ and length $M$, and $C$ is an absolute constant.

For $M=\Theta(n)$, this gives an $o(n)$ cost for deleting $o(n)$ source elements in the weighted formulation. It does **not** by itself justify deleting overloaded points from the target interval.

**Report:** [Residue certificates and weighted stability](reports/erdos708-residue-certificates.md)

---

## 4. Research Status

| Direction | Proposed result | Status |
|---|---|---|
| Large $M$ | $H\le2n+o(n)$ for $M\ge n^{3/2+\varepsilon}$ | Written proof; independent review pending |
| Dense $M$ | $H\le2n$ for $M\le(2+c)n$ | Written proof; independent review pending |
| Polynomially bounded shifts | $H\le2n+o(n)$ | Written proof; independent review pending |
| Arithmetic shift certificates | $H\le2n+o(n)$ for certified shifts | Written proof; independent review pending |
| Weighted stability | $O(m\log(eM/m))$ loss | Written proof; independent review pending |
| Universal bound | $g(n)\le(2+o(1))n$ | **Open** |

---

## 5. Remaining Challenges

**Intermediate interval lengths.** Existing proposed arguments leave a range between $M\approx2n$ and $M\approx n^{3/2+\varepsilon}$ without an unrestricted result.

**Arbitrary shifts.** Polynomially bounded shifts and polynomial congruence certificates do not cover the worst-case shifts.

**Overloaded interval points.** A possible strategy is to remove anomalously loaded target points and prove that only $o(n)$ source elements are left unresolved. The weighted stability theorem could then control their cost, but that transfer step is not yet proved.

**Joint divisibility.** Independent prime-factor estimates can overcount the true covering cost. Intersections of progressions and composite divisibility conditions may provide the necessary savings.

**Independent proof audit.** The newest claims require careful checking for hidden assumptions, edge cases, and possible counterexamples.

---

## 6. Repository Structure

```text
Erdos708-Research/
├── README.md
├── reports/
│   ├── REPORT.md
│   ├── erdos708-power-level-cover (1).md
│   ├── erdos708-density-and-shifts(2).md
│   ├── erdos708-residue-certificates.md
│   ├── erdos708-interval-transport (1).md
│   ├── group-deficit-and-repair.md
│   ├── bounded-prime-factors.md
│   ├── growing-prime-factors.md
│   └── four-prime-lll (1).md
├── code/
│   ├── check.py
│   ├── archive_g3.py
│   └── archive_repetitions.py
└── verification/
    ├── check_output.txt
    ├── archive_g3_output.txt
    └── archive_repetitions_output.txt
```

### Research reports

| Report | Contents |
|---|---|
| [Main research archive](reports/REPORT.md) | Earlier proofs, research directions, experiments |
| [Prime-power covering](reports/erdos708-power-level-cover%20%281%29.md) | Large-$M$ asymptotic approach |
| [Density and shifts](reports/erdos708-density-and-shifts%282%29.md) | Dense case and bounded shifts |
| [Residue certificates](reports/erdos708-residue-certificates.md) | Large shifts, weighted stability, counterexample |
| [Interval transport](reports/erdos708-interval-transport%20%281%29.md) | Transport of divisibility requirements |
| [Group deficit and repair](reports/group-deficit-and-repair.md) | Collision repair |
| [Bounded prime factors](reports/bounded-prime-factors.md) | Structural estimates |
| [Growing prime factors](reports/growing-prime-factors.md) | Extensions in factorization complexity |
| [Four-prime LLL](reports/four-prime-lll%20%281%29.md) | Four-prime structural investigations |

---

## 7. Computational Verification

Python scripts and recorded results are available under [`code/`](code/) and [`verification/`](verification/).

From the repository root:

```bash
python3 code/check.py
python3 code/archive_g3.py
python3 code/archive_repetitions.py
```

Some reports contain additional self-contained Python checks. These experiments do not establish the asymptotic claims.

The latest asymptotic results are **not claimed to be Lean-verified**.

---

## 8. Verification and Research Integrity

This project distinguishes formal proofs, written mathematical arguments, computational evidence, and conjectures. The newly reported asymptotic results are in the **written arguments pending independent verification** category.

No solution to Erdős Problem #708 is claimed. Failed approaches, counterexamples, and proof gaps are retained as part of the research record.

---

## 9. Related Research and References

- [Erdős Problems — Problem #708](https://www.erdosproblems.com/708)
- [DenisUkranian / erdos-708-research](https://github.com/DenisUkranian/erdos-708-research) — related independent research on weighted covering, block certificates, and computational constructions.

---

**Project status (November 25, 2026):** Active research. Partial results proposed; independent verification pending. The universal bound $g(n)\le(2+o(1))n$ remains open.

## 10. Research update — logarithmic templates (29 November 2026)

[Logarithmic template transfer and rare-prefix localization](reports/erdos708-logarithmic-template-transfer.md) develops the third-stage approach following [mixed-anchor compensation](reports/erdos708-mixed-anchor-compensation.md). In the logarithmically sparse range \(M/(\log M)^{K_2}\le n\le M/(\log M)^{K_1}\), \(0<K_1\le K_2\), the written arguments establish stronger quantitative localization of exceptional high prices, a joint logarithmic-budget inequality on regular-prime price tuples, improved medium-load bounds, and shift-uniform rare-prefix localization with growing rank. A separate argument handles saturated small-prime profiles. An additional two-deletion theorem excludes an ultra-sparse nonlargest prime when its price and the largest-prime price have a combined budget at most one plus a fixed small margin. These are partial analytic results with explicitly identified dependencies and finite Wolfram checks; independent review is pending.

**Status:** the third stage is not complete. Universal mixed compensation for the remaining unsaturated rare profiles, the unrestricted dual bound, and \(g(n)\le(2+o(1))n\) remain open. No previous reports have been removed.

Reproducibility: [Wolfram checks](code/verify_708_logarithmic_templates.wl) and [recorded output](verification/logarithmic_templates_output.txt).


## 11. Stopping-prefix transfer (30 November 2026)

[Report](reports/erdos708-stopping-prefix-transfer.md): a layer-cake argument transfers disjoint first-crossing banks with no template-count loss whenever quotient windows admit relative sieve comparison. The coefficient two follows for separated supports satisfying the stated quotient slack. The short-bank exceptional integral is not controlled in general; stage three and the universal asymptotic remain open. [Code](code/verify_708_stopping_prefix.wl) and [finite checks](verification/stopping_prefix_output.txt).

## Research update — exact prefix antichains (30 November 2026)

[Exact significant-prefix transfer](reports/erdos708-exact-prefix-antichain.md) removes replacement losses for long-quotient prefix families by threshold antichains and layer-cake integration of the actual hinge. The short-quotient residual remains open; stage three and the universal coefficient two are not established. [Finite check](code/verify_708_exact_prefix.wl) and [output](verification/exact_prefix_output.txt).

## 13. Root-weighted transfer and short-bank obstruction (30 November 2026)

[Root-weighted transfer and short-bank obstruction](reports/erdos708-rooted-short-bank-transfer.md) gives an adaptive local sieve criterion, a weighted layer-cake allocation of the actual hinge over prime roots, and a strengthened joint logarithmic price constraint using the second-largest prime. The root criterion includes the earlier long-prefix class and some genuinely short rows without double charging. It also constructs positive dual witnesses for which a single short stopping bank has nonempty canonical demand but zero target capacity; these demands have size o(n), so this is an obstruction to a local proof strategy, not a counterexample to the Erdős problem.

**Status:** the integral residual of bad-root weight above one is not controlled universally. Stage three, equation (20), and the universal coefficient two remain open. The written analytic arguments use explicitly stated earlier dependencies; independent review and Lean verification are pending.

[Wolfram code](code/verify_708_rooted_short_bank.wl) and [recorded checks](verification/rooted_short_bank_output.txt).

## 14. Significant-rank compression and rare-factor separation (30 November 2026)

[Report](reports/erdos708-significant-rank-separation.md): for positive witnesses in the logarithmically sparse range, the saturated-profile and large-rank inputs reduce the unsaturated penalty to O(n log D). A fixed-power lower sieve and conditional family counts then compress the significant rank to O(log log D). Explicit growing-rank boundary aggregation excludes overloaded unsaturated rows of small total rough rank. Forced separation of two rare factors in balanced blocks excludes the full source load of all overloaded unsaturated rows with at least two rare significant factors. The second-maximum constraint then yields O(n) for the unsaturated hinge. A further fixed-depth compression is available. These arguments are conditional on the explicitly cited earlier theorems, with independent review pending.

**Status:** the remaining zero-rare and one-rare classes are not fully compensated. The root-deficit integral, stage three, and the universal coefficient two remain open. Prior reports preserved. [Code](code/verify_708_significant_rank.wl) and [recorded Wolfram checks](verification/significant_rank_output.txt).

**Addendum:** The same report, §10, now proves a uniform rank bootstrap with summable losses, yielding tightness of low external price on overloaded unsaturated rows and a reduction to fixed significant rank after truncation. The remaining transfer must account for multiplicities from zero/low-price cofactors; fixed total rough rank does not follow. The full coefficient remains open. [Bootstrap code](code/verify_708_rank_bootstrap.wl) and [checks](verification/rank_bootstrap_output.txt).

## 15. Second-maximum payment — logarithmically sparse stage closure (30 November 2026)

[Full proof](reports/erdos708-second-maximum-payment.md): the missing transfer (21) is proved for the surviving source class of significant-rank separation §10.3. The actual unsaturated hinge is split into the large-rare increment, saturated first-small-rare profiles, and unsaturated expanded profiles. For the last class, deleting the second largest regular prime gives a singleton excess charge and a long quotient bank; overlapping singleton payments are bounded pointwise by the actual hinge. Source multiplicities are retained. The prescribed limit order gives \(\Phi_A(X)\le2n+o(n)\) for arbitrary prices and shifts when \(M/(\log M)^{K_2}\le n\le M/(\log M)^{K_1}\) with fixed \(0<K_1\le K_2\). Ordinary product LP rounding and large-prime restoration then yield \(\tau(A,I)\le2n+o(n)\) in that range.

**Status:** the third stage as stated in §10.3 is closed by a written analytic derivation using the explicitly cited previous theorems. This result has not received independent full-chain review or Lean verification. All other density ranges not covered by existing separate results and the universal coefficient two remain open. No claim that the old root-deficit integral itself vanishes is needed. Earlier open-status reports are retained as historical records.

[Wolfram code](code/verify_708_second_maximum_payment.wl) and [recorded algebraic checks](verification/second_maximum_payment_output.txt).

## 16. Density-adaptive coefficient two (30 November 2026)

[Adaptive proof](reports/erdos708-density-adaptive-square-root.md) re-establishes the rarity, significant-rank and rare-factor separation inputs with density-dependent parameters and applies the second-maximum singleton payment without a fixed-rank bootstrap. For every fixed \(0<c<1\), along sequences with \(t=\log(M/n)\), \(L=\log M\), \(D=\log L\), \(t/(\log D)^2\to\infty\) and \(t\le c\sqrt L\), the written argument gives both \(\Phi_A(X)\le2n+o(n)\) and the ordinary integer product-cover bound \(\tau(A,I)\le2n+o(n)\) uniformly over shifts. This includes the full fixed logarithmic range and extends on both sides of it. Standard sieve estimates are explicitly cited; external review is pending.

**Status:** the logarithmic-range stage is closed by written proofs; the adaptive range extends it. Constant density below known dense strips, much slower diverging deficit, and the gap beyond the square-root logarithmic deficit up to known sparse results remain unresolved in this proof. The universal asymptotic is open. [Wolfram checks](code/verify_708_density_adaptive.wl) and [output](verification/density_adaptive_output.txt).

## 17. Capped full prime-power atoms — intermediate sparsity bridge (30 November 2026)

[Full analytic report](reports/erdos708-capped-prime-power-atoms.md): capping each prime-base price at one gives the exact inequality \(\Phi_A(X)\le\Phi_A(Z)\). Full prime powers can then be used as bounded-price atoms, with exact valuation banks ensuring compatible gcds and distinct root payments. The square-root deficit barrier is removed: for \(t=\log(M/n)\), \(L=\log M\), \(D=\log L\), the written proof gives the ordinary dual and integer coefficient two whenever \(t/(\log D)^2\to\infty\) and \(t\le L/4\). The dual proof alone holds up to \(0.30L\). This overlaps the independent \(n\le M^{0.8201}\) level-cover theorem, which implies the dual bound by weak duality if its proof is accepted. No independent full-chain audit or Lean verification is claimed.

**Status:** intermediate sparsity is bridged conditionally on the cited independent sparse theorem. Constant and slowly diverging density deficits remain open outside separately known dense ranges; a positive-witness example shows why the regular second-maximum bound cannot simply extend to constant density. Stage four and universal coefficient two are not established. [Wolfram code](code/verify_708_capped_atoms.wl) and [recorded checks](verification/capped_atoms_output.txt).

## 18. Arbitrarily slow vanishing density and fixed-gap dense reduction (30 November 2026)

[Full report](reports/erdos708-slow-density-and-fixed-gap.md): a bounded capped-price exponential moment allows the sieve parameter to depend only on \(t=\log(M/n)\) when \(t\to\infty\) and \(t\le2\log\log M\). Ordering the two anchors removes the \(\log\log M\) factor from short-intersection aggregation; moving the small rare cutoff to \((N/U^2)^{1/3}\) ensures every forbidden-prime quotient has length at least \(U\). The written proof establishes the dual and ordinary integer coefficient two in this entire slow-deficit regime. Together with the previous capped-atom theorem and the cited independent sparse result, this covers every vanishing density, conditional on those prior proofs.

At positive density a fixed-gap capped witness can be normalized to a vector with all active base prices bounded below by a fixed positive constant. A direct singleton transfer yields a residual involving the load after deletion of the second largest priced prime, and forces nonnegligible weighted prime mass between \(M^c\) and \(M^{1/3}\), for sufficiently small fixed \(c\). The remaining dense residual is not controlled.

**Status:** stages four and five remain OPEN. The remaining density obstruction is at positive limiting density below or approaching the independent .3920 threshold. No independent full-chain audit or Lean verification is claimed. The prior reports are preserved. [Code](code/verify_708_slow_density.wl) and [recorded checks including warnings](verification/slow_density_output.txt).

## 19. Signed marginal-hinge polynomial: four priced factors (30 November 2026)

[Full report](reports/erdos708-dense-signed-four-factor.md) constructs a signed degree-three polynomial supported only on feasible divisibility monomials. The product-normalized pair correction gives a pointwise lower bound for the actual target hinge on arbitrary target ranks and pays the full excess of every feasible source profile with at most four significant external primes, including a nonzero small-core price. The global two-sided sieve comparison accounts for signed contributions on the canonical complement, source multiplicities from unpriced cofactors, and disjoint saturated/unsaturated target penalties. The resulting residual is bounded by \(14M\mathcal M_5(c)\), forcing nonnegligible active reciprocal mass between \(M^c\) and \(M^{1/5}\) in any fixed-gap price-floor witness. This improves the earlier exponent \(1/3\) inverse localization.

A finite feasible-monomial conjecture with a uniform exponential coefficient bound is sufficient for the remaining dense regime; its implication is proved, but the conjecture is OPEN. 100 deterministic finite random abstract instances admit rationally verified certificates, not a proof of universal feasibility or of coefficient control. Exact examples refute two naive higher-order extensions. **Stages four and five remain OPEN.** Previous vanishing-density results and independent sparse/dense proofs have not been independently re-audited here. [Wolfram code](code/verify_708_four_factor_polynomial.wl), [Möbius check](code/verify_708_mobius_obstruction.wl), [LP test](code/verify_708_feasible_polynomial_lp.py), [recorded output](verification/dense_signed_four_factor_output.txt).

## 20. Feasible-monomial moment duality and ordered sieve certificates (30 November 2026)

[Full report](reports/erdos708-feasible-monomial-moment-duality.md): the exponential coefficient requirement in §7 of the previous report is automatic by Boolean Möbius inversion: any feasible certificate satisfies \(|a_D|\le |D|2^{|D|-1}\le3^{|D|}\). Existence is exactly equivalent by Farkas' lemma to the integrated hinge/cap comparison of two laws with equal feasible inclusion moments and canonical-side support on the threshold complex. An explicit upper/lower ordered inclusion-exclusion construction proves the finite conjecture at unrestricted rank for binary prices and for mixed prices whose fractional weight is at most one on every feasible face (after core normalization). It also bounds a residual for general mixtures. A strict seven-label rational moment example refutes the stronger threshold-by-threshold comparison, not the original integrated conjecture. A box-constrained averaged LP has an exact robust moment-discrepancy dual; proving the needed inequality only for canonical arithmetic measures is sufficient for transfer, with explicit uniform coefficient control.

**Status:** unrestricted mixed-price feasibility and the canonical robust inequality remain OPEN, as do stages four and five. Previous proofs and independent results were not re-audited. [Ordered sieve checks](code/verify_708_ordered_union_sieve.wl), [threshold obstruction](code/verify_708_threshold_moment_obstruction.wl), [recorded results](verification/feasible_monomial_moment_output.txt).

## 21. Moment projection, uniform links and fractional variance (30 November 2026)

[Full report](reports/erdos708-moment-projection-and-fractional-variance.md): signed Boolean projection gives an exact feasible-monomial certificate for uniform cardinality complexes of arbitrary rank and arbitrary fractional prices. The parity assignment on feasible faces is compatible with deletion of any label from an infeasible target. A free-block extension and marginal lifting prove a broader nonuniform class when an order has suitable predecessor links, and give a robust bad-root residual for general complexes. An explicit threshold complex has no such all-good order; another exact moment example refutes unrestricted local marginal lifting, not the integrated conjecture.

Independently, Bernoulli rounding of the known binary certificate gives a core-uniform robust moment bound with error \(\frac12\sum_i w_i(1-w_i)m_\mu(i)\) and coefficient base 1. Its signed arithmetic transfer, using the prior bounded-support/profile estimates, yields \(\Phi_A(Z)\le2n+\frac M2\sum_{p>M^c}z_p(1-z_p)/p+e_{K_0}(c)M+o_c(M)\). This forces nonnegligible macroscopic fractional variance in any fixed positive-density gap witness but does not eliminate it. Neither this penalty nor the bad-root residual may be added as an independent payment of the same target hinge.

**Status:** general integrated (M), full canonical robust (R), and stages four and five remain OPEN. Exact finite checks supplement the analytic proofs; numerical exploratory LP ratios are not proofs. Prior sparse and dense dependencies have not been independently audited. [Uniform/link checks](code/verify_708_uniform_link_lift.wl), [variance and obstruction checks](code/verify_708_fractional_variance.wl), [LP exploration](code/explore_708_moment_ratio.py), [recorded results](verification/moment_projection_variance_output.txt).

## 22. XOR compensation and the remaining low-load obstruction (30 November 2026)

[Full report](reports/erdos708-xor-compensation-and-low-load.md): a refined ordered upper-union sieve has at most one critical suffix on any feasible profile. Two independent Bernoulli masks and their symmetric difference give the universal feasible-monomial minorant \(G_\oplus=W-P_w-\tfrac12P_{2w(1-w)}\). It is bounded by the actual target hinge on all profiles and pays the entire source excess on EVERY overloaded feasible profile, with arbitrary fractional prices, costs and rank (also after core normalization). Its possible positive signed residual is confined to low-load canonical profiles, where the polynomial may be negative. The joint signed arithmetic inequality (14) chooses one certificate per exact profile and retains both negative high-load reserves and unused source slack. A rigorous no-gain result shows that nonpositively correlated global masks cannot macroscopically improve the linear-variance canonical certificate. The report also gives a price-vertex reduction and exact obstructions to clipping and to feasible-monomial support after systematic rounding.

**Status:** full integrated (M), canonical robust (R) with vanishing residual, and stages four and five remain OPEN. In particular paying all overloaded rows does not justify discarding negative values on the canonical complement. Previous proof dependencies and independent results have not been independently re-audited. [XOR checks](code/verify_708_xor_compensation.wl), [obstruction checks](code/verify_708_xor_obstructions.wl), [recorded outputs](verification/xor_compensation_output.txt).

## 23. Interaction-graph repair and exact pair compensation (30 November 2026)

[Full report](reports/erdos708-interaction-repair-and-canonical-obstruction.md): a simultaneous isolation correction repairs negative singleton coefficients in any clique-supported hinge minorant without double spending the target penalty. Its canonical mean improvement can be optimized separately over the coefficients of the isolation selectors. A different feasible polynomial subtracts the exact two-price Jensen gap only on expanded sieve pairs, making every feasible singleton/pair nonnegative and giving a robust weighted triple residual (coefficient base 1). The old four-factor and XOR certificates are retained; the new bound does not uniformly dominate them. An actual canonical positive-density positive witness proves that the unmodified XOR/linear signed reserves plus source-selection slack cannot always cancel their own deficits; this is NOT a fixed-gap counterexample or a failure of the full minimum over other certificates. An exact example refutes greedy maximal-face repair. The capped dual is also checked against the level-cover/ordinary-cover distinction; the independent dense core reduction admits a capped small-profile substitution but its full numerical certificate was not replayed.

**Status:** universal capped dual estimate and stage 4 remain OPEN. Full integrated (M) and vanishing canonical robust (R) remain OPEN. No stage-5 or finite g(9),g(10) work. Previous proof chains not independently audited. [Exact Wolfram checks](code/verify_708_interaction_repair.wl), [recorded outputs](verification/interaction_repair_output.txt).


## 24. Global high-moment cone and simultaneous optimization (30 November 2026)

[Full report](reports/erdos708-global-high-moment-cone.md): exact equivalence of (M) with matching only feasible moments at load above one (or above 1-s with a core), and elimination of all low-load certificate coefficients. A boxed global augmentation identity gives the high-only robust LP as the infimum of the previous boxed optimum over arbitrary low-face source additions. The reduced penalty cone and ratio optimization do not restrict rank. An exact gluing theorem applies under high-face containment and low overlap load. Exact counterexamples show that all unrooted binary comparisons alone, any fixed moment order alone, and the stronger diagonal/maximal-load ratio argument are insufficient.

**Status:** Stage 4 and the universal canonical robust inequality with vanishing error remain OPEN. The high-only reduction does not prove a bound on the remaining global optimum. No stage-5 or finite g(9),g(10) work. [Wolfram checks](code/verify_708_global_high_moment_cone.wl), [recorded outputs](verification/global_high_moment_cone_output.txt).


## 25. Anchored certificates and quadratic overlap compensation (30 November 2026)

[Full report](reports/erdos708-overlap-compensation.md): anchored uniform/free-block certificates give exact gluing across feasible common interfaces and junction-tree separators with arbitrarily large price load. For arbitrary block incidence and fractional participation, a single layer-integrated target minorant subtracts a feasible upper-hinge majorant on each overlap. On canonical measures cheap overlaps have quadratic reciprocal-mass tax, giving an explicit robust lower bound and a vanishing-overlap sufficient class without a fixed rank restriction. Tiny blocks alone cannot cover macroscopic excess at bounded fractional multiplicity. A cheapest-label deletion/link sign lemma and exact obstructions to local one-spare marginal payment and naive largest-label deletion are also proved.

**Status:** universal canonical (R), integrated (M), and stage 4 remain OPEN. The gluing hypotheses with vanishing error are not established for arbitrary fixed-gap witnesses. Prior arithmetic transfer is used as an input, not independently re-audited. No independent repository inspection, no stage-5 or finite g(9),g(10) work. [Exact Wolfram checks](code/verify_708_overlap_compensation.wl), [recorded outputs](verification/overlap_compensation_output.txt).


## 26. Stage 4.5: decomposition rigidity and fractional hyperforests (30 November 2026)

[Full report](reports/erdos708-decomposition-rigidity.md): a two-band canonical arithmetic construction gives a macroscopic unsigned coverage obstruction for uniform/free-simplex blocks at bounded fractional multiplicity. A quantitative giant-block theorem for arbitrary incidence shows that simultaneous vanishing unsigned coverage deficit and overlap tax in this pair-rich example forces a block of almost full reciprocal mass. Running-intersection trees have a related rigidity. A new alternative uses fractional hyperforest constraints to glue exact certificates without overlap tax or a vertex multiplicity bound; feasible-proxy incidence cycles provide a separate tax for general families with controlled coefficients. Signed pair reserves explicitly bypass the two-band obstruction.

**Status:** substage 4.5 and stage 4 remain OPEN. The example is not a fixed-gap counterexample to coefficient two. Existence of adequate signed families for all hypothetical fixed-gap witnesses is not established. Prior arithmetic transfer is used as input. No independent repository inspection, no stage-5 or finite g(9),g(10) work. [Exact Wolfram checks](code/verify_708_decomposition_rigidity.wl), [recorded outputs](verification/decomposition_rigidity_output.txt).


## 27. Stage 4.5: laminar signed duality and bounded-norm conditional lifting (30 November 2026)

[Full report](reports/erdos708-laminar-dual-conditional-lifting.md): the optimal signed fractional hyperforest dual has laminar support. A random-subset dual bound controls the entire reciprocal pair reserve of small blocks without vertex multiplicity restrictions. An arithmetic example shows a macroscopic SIGNED deficit for uniform/free-simplex block hyperforests, bypassed by a global artificially truncated uniform certificate. A separate arbitrary-rank conditional lifting theorem uses exact cheap profiles and a single tail correction with coefficient base max(6,C1), independent of the number of profiles or rank cutoff. It gives a quantitative canonical estimate retaining signed expensive-slice reserves and the full source slack once; even singleton slice payments leave only a cubic expensive-label residual plus adjustable tail error.

**Status:** substage 4.5 and stage 4 remain OPEN. The restricted signed obstruction is not a fixed-gap counterexample. Universal control of the remaining macroscopic conditional optima is not established. Prior transfer used as input; no independent repository inspection or stage-5/finite g(9),g(10) work. [Wolfram checks](code/verify_708_laminar_conditional_lifting.wl), [recorded outputs](verification/laminar_conditional_lifting_output.txt).


## 28. Stage 4.5: exact-budget conditional lifting and signed moment envelopes (30 November 2026)

[Full report](reports/erdos708-exact-budget-signed-envelope.md): exact residual budgets replace the common rank reserve in conditional lifting. A single near-boundary correction gives a uniform coefficient base max(7,2C1) and explicit O(bM) canonical tax, without cheap-rank truncation. Aggregate arithmetic decorrelation compares all bounded conditional polynomial objectives with reciprocal product means; a signed envelope selects weighted-triple or linear payments and retains saturated reserves. A direct necessary condition on every fixed-gap witness, with the full source slack, bounds the mean below 4/3 and accounts for incompatible prime-power pairs. A genuine arithmetic example refutes naive independent convex order.

**Status:** substage 4.5 and stage 4 remain OPEN. Nonlinear macro optima are not universally controlled by the signed envelope or the new necessary constraints. Previous sieve transfer used as input; no independent repository inspection, no stage-5 or finite g(9),g(10) work. [Wolfram checks](code/verify_708_exact_budget_signed_envelope.wl), [recorded outputs](verification/exact_budget_signed_envelope_output.txt).


## 29. Stage 4.5: rooted-half quadratic trigger certificates (30 November 2026)

[Full report](reports/erdos708-rooted-half-quadratic-triggers.md): a two-bin cost partition guarantees that every source increment has a rooted half-budget trigger. A global quadratic minorant uses only admissible intersections, with optimized reciprocal expectation and uniform coefficient base 3. Higher outside-factor moments give a source majorant of base 2. Proved explicit small reciprocal mass and comparable-price low-mean (1/512) regimes, including unbounded rank, and a combined signed conditional estimate using the full source slack once. Added direct third-moment/incompatible-pair constraints for fixed-gap witnesses and a genuine arithmetic obstruction to inferring the sufficient envelope from scalar moment constraints alone.

**Status:** substage 4.5 and stage 4 remain OPEN. The obstruction concerns a sufficient majorant, not a genuine fixed-gap witness or unrestricted certificates. Prior transfer used as input. [Exact Python checks](code/verify_708_rooted_trigger.py), [recorded outputs](verification/rooted_trigger_output.txt).
