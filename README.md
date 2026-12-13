# Erdős–Surányi problem 708

**The universal bound $g(n)\le (2+o(1))n$ remains open.** This repository collects written arguments for special regimes, reductions of the remaining positive-density problem, and finite computational checks. The research baseline is commit `4b319c69` (1 December 2026). [Problem statement](https://www.erdosproblems.com/708)

## Problem and covering criterion

Let $A$ consist of $n$ distinct integers at least two, with maximum $M$, and let $I$ be an interval of $M$ consecutive positive integers. Write $\tau(A,I)$ for the minimum cardinality of a subset $B\subseteq I$ such that $\prod_{a\in A}a$ divides $\prod_{b\in B}b$. Then $g(n)$ is the supremum of $\tau(A,I)$ over these choices. The estimate must hold uniformly over shifts.

For each prime power $q$, let $C_X(q)$ count its multiples in $X$. Requiring $C_B(q)\ge C_A(q)$ at every level defines the stronger minimum $H(A,I)$. Summing level counts gives each prime valuation, hence $\tau(A,I)\le H(A,I)$.

## Results and dependencies

The table describes what the authors claim in the linked arguments. Their full hypotheses and dependencies apply. Independent verification of the full chain is outstanding.

| Direction | Result and scope | Argument |
|---|---|---|
| Prime-power levels | Lean proves $H\le 2n+304n^{1-c_\varepsilon}$ for fixed $\varepsilon>0$, $M\ge n^{3/2+\varepsilon}$ and sufficiently large $n$, uniformly over all integer shifts. | [Level cover](reports/01-coverings/erdos708-power-level-cover.md) · [Lean proof](Erdos708/SignedWindow.lean) |
| Dense intervals and special shifts | For some absolute $c>0$, [Lean proves](Erdos708/PrimeBand.lean) $H\le2n$ for $M\le(2+c)n$ and large $n$. A separate estimate assumes a polynomially bounded shift. Congruence certificates cover further specific shifts. | [Density and shifts](reports/02-density/erdos708-density-and-shifts.md) · [Residue certificates](reports/02-density/erdos708-residue-certificates.md) |
| Vanishing density | The slow-density argument handles arbitrarily slowly diverging $\log(M/n)\le 2\log\log M$. Its synthesis for all $n/M\to0$ depends on the earlier capped-atom and independent sparse arguments. | [Capped atoms](reports/03-transfer/erdos708-capped-prime-power-atoms.md) · [Density synthesis, §§11–12](reports/03-transfer/erdos708-slow-density-and-fixed-gap.md) |
| Dense fractional prices | Feasible-moment duality, signed compensation and conditional lifting give certificates for restricted price and incidence structures. Counterexamples in these reports delimit specific certificates. | [Certificate arguments](reports/04-certificates) · [Rooted triggers](reports/05-global/erdos708-rooted-half-quadratic-triggers.md) |

## What remains at positive density

The latest report's Lemma 1 controls the error when transferring bounded-coefficient feasible polynomials to the arithmetic divisor law. Theorem 1 compares two thresholds in the limiting arithmetic geometry at fixed macroscopic cutoff, uniformly in the prime prices. Its coupling uses the scale-invariant spacing lemma of Arratia, Barbour and Tavaré. Lean verifies Theorem 2 for fixed profiles, a nonnegative quota budget and finite coefficient bounds. [Statements and proofs, §§2–5](reports/05-global/erdos708-stage4-joint-threshold-duality.md)

Equation (11) in §6 asks whether the loss from the worst compatible moment extensions can always be paid by the comparison reserves, saturated profiles and a single source slack. Its sign for all arithmetic witnesses is unknown. The obstructions in §4 explain why replacing the target by independent penalties alone cannot finish the argument. The universal shifted covering estimate and the final integer conclusion remain open. [Global criterion and remaining inequality](reports/05-global/erdos708-stage4-joint-threshold-duality.md)

## Lean verification

[![Lean verification](https://github.com/redlydi/Erdos708-Research/actions/workflows/lean.yml/badge.svg?branch=research%2Flean-formal-verification)](https://github.com/redlydi/Erdos708-Research/actions/workflows/lean.yml)

[Key results and Lean coverage](docs/key-results.md) groups results across all five report directories. Of the 15 selected research targets, 10 are formally verified, 3 are partially verified and 2 are open. Other unverified result families are listed in the table. The [full Lean build and audit](https://github.com/redlydi/Erdos708-Research/actions/runs/49102776564) passed all 435 declarations at `e3f913c`. The [scoped audit #322](https://github.com/redlydi/Erdos708-Research/actions/runs/49104462304) confirms 12 additional declarations; the [scoped audit #326](https://github.com/redlydi/Erdos708-Research/actions/runs/49104713834) confirms ten dense-PDF components; the [scoped audit #330](https://github.com/redlydi/Erdos708-Research/actions/runs/49104854386) confirms four additional sieve/quotient components; 461 of 464 registered declarations have evidence. All report groups have at least partial or conditional evidence except the two open groups. The current aggregate build remains unconfirmed. The wider asymptotic report groups are not established. Report-group coverage is tracked separately.

- The finite covering reduction includes $\tau\le H$, the exact minimum-deficit identity and $\tau\le 2n-1$ for nonempty inputs with at most two distinct prime divisors per element. [Covering and repair proofs](Erdos708/Deficit.lean) · [Two-prime bound](Erdos708/Reserve.lean)
- For every fixed $\varepsilon>0$, Lean proves the full power saving at $M\ge n^{3/2+\varepsilon}$, with $c_\varepsilon=\min(\varepsilon,1)/8$ and a threshold in $n$ depending only on $\varepsilon$. Both $H$ and $\tau$ satisfy the bound on every integer shift. The finite theorem also gives $H\le 2n-1$ for nonempty inputs and $M\ge(2n-1)^3$. [Asymptotic proof](Erdos708/LargeMAsymptotic.lean) · [All integer shifts](Erdos708/SignedWindow.lean)
- At $M\ge n^{1+\varepsilon}$, Lean verifies $H,\tau\le 2n+352n^{1-\min(\varepsilon,1)/8}$ when the target endpoint is at most $M^K$, or when the shift is congruent to such a shift modulo $\operatorname{lcm}(1,\ldots,M)$. The threshold in $n$ depends on $\varepsilon$ and $K\ge1$. [Polynomial-shift proof](Erdos708/PolynomialShift.lean)
- For an arithmetic shift certificate, Lean verifies $H,\tau\le 2n+1376n^{1-\min(\varepsilon,1)/8}$ at $M\ge n^{1+\varepsilon}$. The nonzero polynomial has degree at most $D$, coefficients bounded by $M^K$, and value at the shift divisible by the period. The threshold depends only on $\varepsilon,D,K$. The covering proof also applies if the polynomial value is divisible by every additional mixed label at the extraction cutoff. [Certificate theorem](Erdos708/ResidueAsymptotic.lean)
- **Strict dense extension.** There are absolute constants $c>0$ and $N$ such that $H\le 2n$ for $n\ge N$ and $M\le(2+c)n$, uniformly over shifts. The proof gives existence of $c$. The bound 0.996 in the [middle-band proof](Erdos708/PrimeBand.lean) concerns a reciprocal sum. [Factorial moments](Erdos708/DenseFactorial.lean) · [Uniform gap and rounding](Erdos708/DenseGap.lean)
- **Product LP and overlap.** [Strong duality](Erdos708/ProductLP.lean) and [valuation repair](Erdos708/ProductRounding.lean) give $Q\le\tau\le Q+\pi(M)$. [Weighted stability](Erdos708/WeightedStabilityProof.lean) controls the effect of $m\ge1$ omissions by $(32/\log(3/2))m\log(eM/m)$ at density at most one half. For $M=\Theta(n)$ and $2n\le M$, the [overlap corollary](Erdos708/Overlap.lean) proves $\tau\le 2n+o(n)$ if a Boolean bank of size at most $2n+o(n)$ contains all but $o(n)$ source points and its $k$ divisibility tests satisfy $3^k=o(\log M)$.
- **Global criterion.** The [arithmetic estimate](Erdos708/ArithmeticMoments.lean) and [uniform lower-hinge transfer](Erdos708/Interpolation.lean) prove Lemma 1. For Theorem 2, [moment duality](Erdos708/MomentDuality.lean), [minimax](Erdos708/GlobalCriterion.lean) and [profile assembly](Erdos708/ProfileCriterion.lean) establish equality of (8) and (9) with a common price per label. The comparison in Theorem 1 still needs the marked limit and spacing coupling. Inequality (11) remains open.
- **Certificates.** The [signed marginal bound](Erdos708/SignedMarginal.lean), [global gluing theorem](Erdos708/GlobalGluing.lean) and [exact-budget lift](Erdos708/BudgetBoundary.lean) are verified. The [six-label example](Erdos708/LinkObstruction.lean) rules out a local slack certificate. The integrated inequality remains open.
- **Transfer inputs.** Lean proves [capped moment and entropy estimates](Erdos708/CappedMoments.lean) for every common truncation $J\ge M$ and a [finite anchor-family inequality](Erdos708/AnchorFamilies.lean) under bank estimates. [Rank loss](Erdos708/AnchorLoss.lean), the [uniform long-window sieve](Erdos708/AnchorSieve.lean) and the [singleton quotient bound](Erdos708/AnchorBank.lean) are proved. The upper sieve for shorter pair windows and the separate slow-density regime remain outstanding.
- **Limit of the abstract model.** [Joint thresholds §4.3](Erdos708/AbstractObstruction.lean) proves the interpolation gap and rules out a positive representation on feasible masks. This example lacks arithmetic geometry.

The [report index](docs/report-coverage.md) covers all 46 reports in 85 overlapping result groups. It separates proved implications from the applications that still need their hypotheses. The [machine-readable index](formal/coverage.json) links these rows to declarations. A kernel audit checks the exact Lean propositions. It cannot by itself establish equivalence to the source texts.

Use Elan with the version in [lean-toolchain](lean-toolchain). Run `lake build`, `python3 formal/audit.py` and `python3 formal/check_coverage.py` from the repository root. The workflow shows the targeted Mathlib cache command and publishes the logs, theorem evidence and local dependency graph. [Theorem register](formal/theorems.json) · [Confirmed Lean CI](https://github.com/redlydi/Erdos708-Research/actions/runs/49102776564) · [Progress and reproduction](LEAN_PROGRESS.md)

## Reading and reproducing the research

- Browse the [thematic report catalogue](reports/README.md) or locate a statement for Lean in the [source register](docs/claims.md).
- Run `python code/python/verify_708_rooted_trigger.py` for the exact rational trigger checks. The exploratory linear programs additionally use NumPy and SciPy. [Python programs](code/python)
- Run Wolfram Language scripts with `wolframscript -file <path>` in an installation with a kernel. Compare with the [recorded outputs](results). Finite checks address the identities and instances specified in each report. [Wolfram scripts](code/wolfram)
- The [archive](archive/README.md) preserves earlier research snapshots, including their original Lean sources, and the previous chronological overview.


