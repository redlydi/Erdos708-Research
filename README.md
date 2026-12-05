# Erdős–Surányi problem 708

**The universal bound $g(n)\le (2+o(1))n$ remains open.** This repository collects written arguments for special regimes, reductions of the remaining positive-density problem, and finite computational checks. The research baseline is commit `4b319c69` (1 December 2026). [Problem statement](https://www.erdosproblems.com/708)

## Problem and covering criterion

Let $A$ consist of $n$ distinct integers at least two, with maximum $M$, and let $I$ be an interval of $M$ consecutive positive integers. Write $\tau(A,I)$ for the minimum cardinality of a subset $B\subseteq I$ such that $\prod_{a\in A}a$ divides $\prod_{b\in B}b$. Then $g(n)$ is the supremum of $\tau(A,I)$ over these choices. The estimate must hold uniformly over shifts.

For each prime power $q$, let $C_X(q)$ count its multiples in $X$. Requiring $C_B(q)\ge C_A(q)$ at every level defines the stronger minimum $H(A,I)$. Summing level counts gives each prime valuation, hence $\tau(A,I)\le H(A,I)$.

## Results and dependencies

The table describes what the authors claim in the linked arguments. Their full hypotheses and dependencies apply. Independent verification of the full chain is outstanding.

| Direction | Result and scope | Argument |
|---|---|---|
| Prime-power levels | For fixed $\varepsilon>0$ and $M\ge n^{3/2+\varepsilon}$, the report gives $H\le 2n+O_\varepsilon(n^{1-c_\varepsilon})$ with $c_\varepsilon>0$. | [Level cover](reports/01-coverings/erdos708-power-level-cover.md) |
| Dense intervals and special shifts | For some absolute $c>0$, the report gives $H\le2n$ for $M\le(2+c)n$ and large $n$. A separate estimate assumes a polynomially bounded shift. Congruence certificates cover further specific shifts. | [Density and shifts](reports/02-density/erdos708-density-and-shifts.md) · [Residue certificates](reports/02-density/erdos708-residue-certificates.md) |
| Vanishing density | The slow-density argument handles arbitrarily slowly diverging $\log(M/n)\le 2\log\log M$. Its synthesis for all $n/M\to0$ depends on the earlier capped-atom and independent sparse arguments. | [Capped atoms](reports/03-transfer/erdos708-capped-prime-power-atoms.md) · [Density synthesis, §§11–12](reports/03-transfer/erdos708-slow-density-and-fixed-gap.md) |
| Dense fractional prices | Feasible-moment duality, signed compensation and conditional lifting give certificates for restricted price and incidence structures. Counterexamples in these reports delimit specific certificates. | [Certificate arguments](reports/04-certificates) · [Rooted triggers](reports/05-global/erdos708-rooted-half-quadratic-triggers.md) |

## What remains at positive density

The latest report's Lemma 1 controls the error when transferring bounded-coefficient feasible polynomials to the arithmetic divisor law. Theorem 1 compares two thresholds in the limiting arithmetic geometry at fixed macroscopic cutoff, uniformly in the prime prices. Its coupling uses the scale-invariant spacing lemma of Arratia, Barbour and Tavaré. Theorem 2 gives a finite minimax criterion for fixed profiles, quota and coefficient bounds. [Statements and proofs, §§2–5](reports/05-global/erdos708-stage4-joint-threshold-duality.md)

Equation (11) in §6 asks whether the loss from the worst compatible moment extensions can always be paid by the comparison reserves, saturated profiles and a single source slack. Its sign for all arithmetic witnesses is unknown. The obstructions in §4 explain why replacing the target by independent penalties alone cannot finish the argument. The universal shifted covering estimate and the final integer conclusion remain open. [Global criterion and remaining inequality](reports/05-global/erdos708-stage4-joint-threshold-duality.md)

## Reading and reproducing the research

- Browse the [thematic report catalogue](reports/README.md) or locate a statement for Lean in the [source register](docs/claims.md).
- Run `python code/python/verify_708_rooted_trigger.py` for the exact rational trigger checks. The exploratory linear programs additionally use NumPy and SciPy. [Python programs](code/python)
- Run Wolfram Language scripts with `wolframscript -file <path>` in an installation with a kernel. Compare with the [recorded outputs](results). Finite checks address the identities and instances specified in each report. [Wolfram scripts](code/wolfram)
- The [archive](archive/README.md) preserves earlier research snapshots, including their original Lean sources, and the previous chronological overview.
