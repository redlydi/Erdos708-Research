# Key results and Lean coverage

The tables group related claims by mathematical conclusion. The first table follows the requested priorities. The [target register](../formal/targets.json) tracks these eight and seven other milestones. A verified component of a partial result is linked explicitly. “Unverified” means no complete Lean proof was identified for the stated result. It makes no judgment about the written proof. The [declaration register](../formal/theorems.json) gives the precise Lean statements and evidence.

## Priority results

| Result and source | Status | Verified scope and remaining argument |
|---|---|---|
| 1. [Strict dense extension](../reports/02-density/erdos708-density-and-shifts.md), $M≤(2+c)n$ | PARTIALLY FORMALIZED | [Second moment and rigidity](../Erdos708/DenseSaturationMoments.lean) retain the forbidden-pair loss. [Rounding](../Erdos708/DenseRounding.lean) gives the finite bound conditional on a reciprocal gap. The uniform gap still needs the limiting argument, higher moments and the middle-band estimate. |
| 2. [Slowly vanishing density](../reports/03-transfer/erdos708-slow-density-and-fixed-gap.md), $t=\log(M/n)→∞$, $t≤2\log\log M$ | PARTIALLY FORMALIZED | [Full-base cap](../Erdos708/Cap.lean) and [weighted moments](../Erdos708/WeightedExponential.lean) are available. Uniform sieve errors, rare-profile separation, boundary estimates and the synthesis for all vanishing densities remain. |
| 3. [Anchor-family transfer, Theorem 4](../reports/03-transfer/erdos708-anchor-family-transfer.md) | PARTIALLY FORMALIZED | [Finite transfer](../Erdos708/AnchorFamilies.lean) bounds the union using the reciprocal LCM sum and the actual short-pair error. Single-bank lower and long-pair upper bounds are hypotheses. The valuation-bank sieve estimates remain. |
| 4. [Arithmetic moment transfer, Lemma 1](../reports/05-global/erdos708-stage4-joint-threshold-duality.md#L29-L35) | FORMALLY VERIFIED | [Estimate (2)](../Erdos708/ArithmeticMoments.lean) with absolute factor log 4, integer budget $N=⌊X⌋$ and integer prime cutoff. A real cutoff can be rounded up since primes are integers. [Mask inversion and uniform lower-hinge transfer](../Erdos708/Interpolation.lean) choose the cutoff before the budget and prices. The separate signed-measure assertion following the lemma is excluded. |
| 5. [Joint thresholds, Theorem 1](../reports/05-global/erdos708-stage4-joint-threshold-duality.md#L39) | PARTIALLY FORMALIZED | [Hinge identity](../Erdos708/Threshold.lean), [deletion identities](../Erdos708/Deletion.lean) and the arithmetic comparison above. The marked limit, spacing coupling and uniform comparison with the independent law remain. |
| 6. [Global minimax criterion, Theorem 2](../reports/05-global/erdos708-stage4-joint-threshold-duality.md#L136) | PARTIALLY FORMALIZED | [Single shared quota](../Erdos708/FiniteQuota.lean) has attained primal and dual optima of equal value. The profile minorant LP and interchange of extrema in (8)–(9) remain. |
| 7. [Product-cover LP duality](../reports/02-density/erdos708-density-and-shifts.md#L30) | PARTIALLY FORMALIZED | [Weak duality](../Erdos708/WeakDual.lean) and [box sparsification](../Erdos708/FractionalRounding.lean) are proved. Equality of fractional and price optima and the complete rounding/repair argument for $τ≤Q+π(M)$ remain. |
| 8. [Overlap corollary](../reports/02-density/erdos708-residue-certificates.md#L39) | PARTIALLY FORMALIZED | [Discrepancy, cover and price bounds](../Erdos708/BooleanDivisibility.lean) allow overlapping tests. For $M=Θ(n)$, $2n≤M$ and $3^k=o(\log M)$ the final asymptotic transfer to $τ$ still needs the LP upper bound and prime counting. |

## Other principal results and dependencies

| Result family | Status | Scope |
|---|---|---|
| [Prime-power covering](../reports/01-coverings/erdos708-power-level-cover.md) and [deficit repair](../reports/01-coverings/group-deficit-and-repair.md) | FORMALLY VERIFIED | [Level dominance implies product divisibility](../Erdos708/Cover.lean), [exact minimum-deficit identity](../Erdos708/Deficit.lean). |
| Two-prime support and cubic range | FORMALLY VERIFIED | For nonempty sources, [two primes per row](../Erdos708/Reserve.lean) or [$M≥(2n-1)^3$](../Erdos708/Cubic.lean) gives $τ≤2n-1$. |
| Large intervals | FORMALLY VERIFIED | [Power saving](../Erdos708/SignedWindow.lean) for every integer shift at $M≥n^{3/2+ε}$. |
| Special shifts and arithmetic certificates | FORMALLY VERIFIED | At $M≥n^{1+ε}$, [polynomial endpoint and period](../Erdos708/PolynomialShift.lean) and [residue certificate](../Erdos708/ResidueAsymptotic.lean) under their stated bounds. |
| Weighted stability | FORMALLY VERIFIED | [Logarithmic deletion loss and square-root consequence](../Erdos708/WeightedStabilityProof.lean) under the half-density condition. |
| [Capped prime-power prices](../reports/03-transfer/erdos708-capped-prime-power-atoms.md) | FORMALLY VERIFIED | [Exact cap dominance](../Erdos708/Cap.lean) only. The sparse theorem needs additional estimates. |
| [Rooted half](../reports/05-global/erdos708-rooted-half-quadratic-triggers.md) | PARTIALLY FORMALIZED | [Two-bin cost lemma](../Erdos708/Partition.lean) proved. Quadratic triggers and source majorants remain. |
| [Higher-rank and exceptional-shift covering](../reports/01-coverings) | UNVERIFIED | General bounded and growing ranks, four-prime local lemma, rank three, joint $33/200$ threshold, composite divisor transport and almost-all shifts. Factor split and collision estimates alone do not establish these conclusions. |
| [Dense refinements](../reports/02-density) | UNVERIFIED | Heavy optimum restrictions, profile compensation, dense reserve, terminal cofactor compression and synthesis beyond the proved regimes. |
| [Sparse and fixed-gap transfer](../reports/03-transfer) | UNVERIFIED | Adaptive square-root and second-maximum estimates, significant-rank separation, ordered anchors, short-bank and mixed-anchor compensation, fixed-gap inverse bound. |
| [Prefix and template methods](../reports/03-transfer) | UNVERIFIED | Stopping and relative prefixes, exact antichain transfer, gap removal, joint loads and logarithmic templates. |
| [Moment certificates](../reports/04-certificates) | UNVERIFIED | Feasible-monomial duality, projection and fractional variance, high-moment cone, signed four-factor bound. |
| [Compensation certificates](../reports/04-certificates) | UNVERIFIED | Overlap gluing, XOR low-load compensation, interaction repair and canonical obstruction. These differ from the Boolean-bank corollary above. |
| [Signed and global certificates](../reports/05-global) | UNVERIFIED | Signed-measure total variation, signed transfer, mixed and higher-order certificates, exact-budget envelope, laminar lifting, decomposition rigidity and the counterexamples in §4 of the joint-threshold report. |
| [Inequality (11)](../reports/05-global/erdos708-stage4-joint-threshold-duality.md#L163) and [universal coefficient two](../README.md) | OPEN | No universal proof is claimed. |

This is a result-level guide across the five report directories. Rows can group multiple theorems and overlap with milestones. They cannot be summed to count distinct mathematical assertions. Historical endpoint checks and computational experiments are excluded from the proof totals for research targets.
