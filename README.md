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
| Dense intervals and special shifts | For some absolute $c>0$, the report gives $H\le2n$ for $M\le(2+c)n$ and large $n$. A separate estimate assumes a polynomially bounded shift. Congruence certificates cover further specific shifts. | [Density and shifts](reports/02-density/erdos708-density-and-shifts.md) · [Residue certificates](reports/02-density/erdos708-residue-certificates.md) |
| Vanishing density | The slow-density argument handles arbitrarily slowly diverging $\log(M/n)\le 2\log\log M$. Its synthesis for all $n/M\to0$ depends on the earlier capped-atom and independent sparse arguments. | [Capped atoms](reports/03-transfer/erdos708-capped-prime-power-atoms.md) · [Density synthesis, §§11–12](reports/03-transfer/erdos708-slow-density-and-fixed-gap.md) |
| Dense fractional prices | Feasible-moment duality, signed compensation and conditional lifting give certificates for restricted price and incidence structures. Counterexamples in these reports delimit specific certificates. | [Certificate arguments](reports/04-certificates) · [Rooted triggers](reports/05-global/erdos708-rooted-half-quadratic-triggers.md) |

## What remains at positive density

The latest report's Lemma 1 controls the error when transferring bounded-coefficient feasible polynomials to the arithmetic divisor law. Theorem 1 compares two thresholds in the limiting arithmetic geometry at fixed macroscopic cutoff, uniformly in the prime prices. Its coupling uses the scale-invariant spacing lemma of Arratia, Barbour and Tavaré. Theorem 2 gives a finite minimax criterion for fixed profiles, quota and coefficient bounds. [Statements and proofs, §§2–5](reports/05-global/erdos708-stage4-joint-threshold-duality.md)

Equation (11) in §6 asks whether the loss from the worst compatible moment extensions can always be paid by the comparison reserves, saturated profiles and a single source slack. Its sign for all arithmetic witnesses is unknown. The obstructions in §4 explain why replacing the target by independent penalties alone cannot finish the argument. The universal shifted covering estimate and the final integer conclusion remain open. [Global criterion and remaining inequality](reports/05-global/erdos708-stage4-joint-threshold-duality.md)

## Lean verification

[![Lean verification](https://github.com/redlydi/Erdos708-Research/actions/workflows/lean.yml/badge.svg?branch=research%2Flean-formal-verification)](https://github.com/redlydi/Erdos708-Research/actions/workflows/lean.yml)

[Key results and Lean coverage](docs/key-results.md) groups results across all five report directories. Of the 15 selected research targets, 6 are formally verified, 7 are partially formalized and 2 are open. Other unverified result families are listed in the table. Lean checks 223 public declarations, including 16 historical theorems. The 614 source entries include commentary and repeated claims. [Source intake](formal/intake.json) · [Research targets](formal/targets.json)

- The finite covering reduction includes $\tau\le H$, the exact minimum-deficit identity and $\tau\le 2n-1$ for nonempty inputs with at most two distinct prime divisors per element. [Covering and repair proofs](Erdos708/Deficit.lean) · [Two-prime bound](Erdos708/Reserve.lean)
- For every fixed $\varepsilon>0$, Lean proves the full power saving at $M\ge n^{3/2+\varepsilon}$, with $c_\varepsilon=\min(\varepsilon,1)/8$ and a threshold in $n$ depending only on $\varepsilon$. Both $H$ and $\tau$ satisfy the bound on every integer shift. The finite theorem also gives $H\le 2n-1$ for nonempty inputs and $M\ge(2n-1)^3$. [Asymptotic proof](Erdos708/LargeMAsymptotic.lean) · [All integer shifts](Erdos708/SignedWindow.lean)
- At $M\ge n^{1+\varepsilon}$, Lean verifies $H,\tau\le 2n+352n^{1-\min(\varepsilon,1)/8}$ when the target endpoint is at most $M^K$, or when the shift is congruent to such a shift modulo $\operatorname{lcm}(1,\ldots,M)$. The threshold in $n$ depends on $\varepsilon$ and $K\ge1$. [Polynomial-shift proof](Erdos708/PolynomialShift.lean)
- For an arithmetic shift certificate, Lean verifies $H,\tau\le 2n+1376n^{1-\min(\varepsilon,1)/8}$ at $M\ge n^{1+\varepsilon}$. The nonzero polynomial has degree at most $D$, coefficients bounded by $M^K$, and value at the shift divisible by the period. The threshold depends only on $\varepsilon,D,K$. The covering proof also applies if the polynomial value is divisible by every additional mixed label at the extraction cutoff. [Certificate theorem](Erdos708/ResidueAsymptotic.lean)
- For sources occupying at most half of the canonical bank, Lean verifies the weighted-optimum stability bound with error $(32/\log(3/2))m\log(eM/m)$ for $m\ge1$ omitted entries. The finite LP rounding and the reduction of the strict dense extension to the uniform near-saturation gap are verified. The Boolean-bank covering bound is verified for any finite family of divisibility tests. The product-divisibility overlap corollary still needs the upper LP bound by the weighted optimum. [Weighted stability proof](Erdos708/WeightedStabilityProof.lean) · [Dense reduction](Erdos708/DenseRounding.lean) · [Boolean-bank cover](Erdos708/BooleanDivisibility.lean)
- The [arithmetic moment bound](Erdos708/ArithmeticMoments.lean) and [uniform lower-hinge transfer](Erdos708/Interpolation.lean) prove Lemma 1. Lean also verifies [dense second-moment rigidity](Erdos708/DenseSaturationMoments.lean), [finite anchor transfer under bank estimates](Erdos708/AnchorFamilies.lean) and [one-quota duality](Erdos708/FiniteQuota.lean). The December comparison has kernel proofs of the hinge identity (5) and the finite deletion identities around (6). The stochastic coupling and minimax theorem remain unverified. Inequality (11) remains open. [Threshold and deletion proofs](Erdos708/Deletion.lean)

Use Elan with the version in [lean-toolchain](lean-toolchain). Run `lake build` and `python3 formal/audit.py` from the repository root. The workflow shows the targeted Mathlib cache command and publishes the logs, theorem evidence and local dependency graph. [Theorem register](formal/theorems.json) · [Confirmed Lean CI](https://github.com/redlydi/Erdos708-Research/actions/runs/49003377035) · [Progress and reproduction](LEAN_PROGRESS.md)

## Reading and reproducing the research

- Browse the [thematic report catalogue](reports/README.md) or locate a statement for Lean in the [source register](docs/claims.md).
- Run `python code/python/verify_708_rooted_trigger.py` for the exact rational trigger checks. The exploratory linear programs additionally use NumPy and SciPy. [Python programs](code/python)
- Run Wolfram Language scripts with `wolframscript -file <path>` in an installation with a kernel. Compare with the [recorded outputs](results). Finite checks address the identities and instances specified in each report. [Wolfram scripts](code/wolfram)
- The [archive](archive/README.md) preserves earlier research snapshots, including their original Lean sources, and the previous chronological overview.
