# Key results and Lean coverage

The tables group related claims by mathematical conclusion. The first table follows the requested priorities. The [target register](../formal/targets.json) tracks these eight and seven other milestones. A verified component of a partial result is linked explicitly. “Unverified” means no complete Lean proof was identified for the stated result. It makes no judgment about the written proof. The [declaration register](../formal/theorems.json) gives the precise Lean statements and evidence.

The [per-report index](report-coverage.md) lists the results and limitations across all 46 reports. **CONDITIONALLY VERIFIED** means the implication is checked and its outstanding premises are listed. **PARTIALLY VERIFIED** means only components have been checked. **PROOF GAP** is reserved for a demonstrated gap in the mathematical argument. A hypothesis in an original theorem is part of its statement.

## Priority results

| Result and source | Status | Verified scope and remaining argument |
|---|---|---|
| 1. [Strict dense extension](../reports/02-density/erdos708-density-and-shifts.md), $M≤(2+c)n$ | FORMALLY VERIFIED | [Strict dense theorem](../Erdos708/PrimeBand.lean) for all sufficiently large $n$, uniformly over shifts. [Moment bounds](../Erdos708/DenseFactorial.lean), [reciprocal tails](../Erdos708/DenseMass.lean), [limit and rounding](../Erdos708/DenseGap.lean) and the [weighted prime sum](../Erdos708/PrimeLog.lean) discharge the gap hypothesis. No explicit $c$ is claimed. |
| 2. [Slowly vanishing density](../reports/03-transfer/erdos708-slow-density-and-fixed-gap.md), $t=\log(M/n)→∞$, $t≤2\log\log M$ | PARTIALLY VERIFIED | [Full-base cap](../Erdos708/Cap.lean) and [capped moments](../Erdos708/CappedMoments.lean) give the mean bound 8 and the subset entropy inequality for truncations $J≥M$ under §2 hypotheses. Lean verifies all three §3 sieve estimates, including the shift-uniform relative error 5 exp(9/10) B^(-90). It bounds both discarded source prices, sums saturated retained profiles against the full entropy budget and bounds the ordered short quotient windows in §6. Section 4 now has a shifted factorial count and a lower bound for the actual hinge at exact rank. [Lean CI #865](https://github.com/redlydi/Erdos708-Research/actions/runs/49384070841). Still needed are the eventual parameter bounds, the rare-pool and regular-prime estimates, both rank cutoffs, the arithmetic root and boundary applications, the ordered limits and §11 rounding. The independent sparse theorem enters only the wider synthesis. |
| 3. [Anchor-family transfer, Theorem 4](../reports/03-transfer/erdos708-anchor-family-transfer.md) | PARTIALLY VERIFIED | [Finite transfer](../Erdos708/AnchorFamilies.lean) bounds the union using the reciprocal LCM sum and the actual short-pair error. The [rank tail](../Erdos708/AnchorRank.lean) bounds the number of high-rank rows. [Lemma 3](../Erdos708/AnchorLoss.lean) bounds the omitted load by $o(n)$. [Lemma 1 (3)](../Erdos708/AnchorSieve.lean) and the [singleton lower bound](../Erdos708/AnchorBank.lean) hold in quotient windows. The exact-profile identification and the upper sieve (2) for pair windows of length at least $U$ remain. |
| 4. [Arithmetic moment transfer, Lemma 1](../reports/05-global/erdos708-stage4-joint-threshold-duality.md#L29-L35) | FORMALLY VERIFIED | [Estimate (2)](../Erdos708/ArithmeticMoments.lean) with absolute factor log 4, integer budget $N=⌊X⌋$ and integer prime cutoff. A real cutoff can be rounded up since primes are integers. [Mask inversion and uniform lower-hinge transfer](../Erdos708/Interpolation.lean) choose the cutoff before the budget and prices. The separate signed-measure assertion following the lemma is excluded. |
| 5. [Joint thresholds, Theorem 1](../reports/05-global/erdos708-stage4-joint-threshold-duality.md#L39) | PARTIALLY VERIFIED | [Hinge identity](../Erdos708/Threshold.lean), [deletion identities](../Erdos708/Deletion.lean) and the arithmetic comparison above. The marked limit, spacing coupling and uniform comparison with the independent law remain. |
| 6. [Global minimax criterion, Theorem 2](../reports/05-global/erdos708-stage4-joint-threshold-duality.md#L136) | FORMALLY VERIFIED | [Separate profile optima](../Erdos708/ProfileCriterion.lean) equal the joint value (9) by [moment LP duality](../Erdos708/MomentDuality.lean), [affine minimax](../Erdos708/Minimax.lean), [hinge exchange](../Erdos708/GlobalCriterion.lean) and [quota duality](../Erdos708/FiniteQuota.lean). The real-valued optimization uses $m_*≥0$ so prices are feasible. Set the budget and quota weights to zero to omit the quota. |
| 7. [Product-cover LP duality](../reports/02-density/erdos708-density-and-shifts.md#L30) | FORMALLY VERIFIED | [Attained strong duality](../Erdos708/ProductLP.lean), [sparsification](../Erdos708/FractionalRounding.lean) and [repair](../Erdos708/ProductRounding.lean) yield $τ≤Q+π(M)$. The least admissible nonnegative slack for fixed fractional weights is the positive part of the deficit. |
| 8. [Overlap corollary](../reports/02-density/erdos708-residue-certificates.md#L39) | FORMALLY VERIFIED | [Discrepancy and price bounds](../Erdos708/BooleanDivisibility.lean) and the [asymptotic corollary](../Erdos708/Overlap.lean) apply for $M=Θ(n)$ and $2n≤M$ with sublinear omissions, bank size at most $2n+o(n)$ and $3^k=o(\log M)$. Tests may overlap and vary with the instance. |

## Other principal results and dependencies

| Result family | Status | Scope |
|---|---|---|
| [Prime-power covering](../reports/01-coverings/erdos708-power-level-cover.md) and [deficit repair](../reports/01-coverings/group-deficit-and-repair.md) | FORMALLY VERIFIED | [Level dominance implies product divisibility](../Erdos708/Cover.lean), [exact minimum-deficit identity](../Erdos708/Deficit.lean). |
| Two-prime support and cubic range | FORMALLY VERIFIED | For nonempty sources, [two primes per row](../Erdos708/Reserve.lean) or [$M≥(2n-1)^3$](../Erdos708/Cubic.lean) gives $τ≤2n-1$. |
| Large intervals | FORMALLY VERIFIED | [Power saving](../Erdos708/SignedWindow.lean) for every integer shift at $M≥n^{3/2+ε}$. |
| Special shifts and arithmetic certificates | FORMALLY VERIFIED | At $M≥n^{1+ε}$, [polynomial endpoint and period](../Erdos708/PolynomialShift.lean) and [residue certificate](../Erdos708/ResidueAsymptotic.lean) under their stated bounds. |
| Weighted stability | FORMALLY VERIFIED | [Logarithmic deletion loss and square-root consequence](../Erdos708/WeightedStabilityProof.lean) under the half-density condition. |
| [Capped prime-power prices](../reports/03-transfer/erdos708-capped-prime-power-atoms.md) | FORMALLY VERIFIED | [Exact cap dominance](../Erdos708/Cap.lean) only. The sparse theorem needs additional estimates. |
| [Rooted half](../reports/05-global/erdos708-rooted-half-quadratic-triggers.md) | PARTIALLY VERIFIED | [Two-bin cost lemma](../Erdos708/Partition.lean) proved. Quadratic triggers and source majorants remain. |
| [Grouped Hall criterion](../Erdos708/GroupedHall.lean) | FORMALLY VERIFIED | Joint allocation under the report's subfamily ratio bounds after reservation. |
| [Heavy demand](../Erdos708/HeavyDemand.lean) | FORMALLY VERIFIED | Necessary demand for each heavy prime and the discounted budget saving identity at an attained minimum. |
| [Prefix transfer](../Erdos708/PrefixTransfer.lean) | CONDITIONALLY VERIFIED | Finite layer comparison assumes covering banks, disjoint threshold witnesses and a relative count bound at every level. |
| [Signed marginal target lemma](../Erdos708/SignedMarginal.lean) | FORMALLY VERIFIED | Arbitrary target rank. The source inequality for four factors is separate. |
| [Automatic coefficient bound](../Erdos708/CertificateBounds.lean) and [global gluing](../Erdos708/GlobalGluing.lean) | FORMALLY VERIFIED | Boolean inversion, low-face vanishing and ordered gluing with bounded interface weight. |
| [Fractional variance](../Erdos708/FractionalVariance.lean) | FORMALLY VERIFIED | Product inequality (14) for every finite price vector in the unit cube. |
| [Moment comparisons](../Erdos708/RobustComparison.lean) | CONDITIONALLY VERIFIED | (13) and (17) need the source and target inequalities of the respective boxed certificates. |
| [Six-label link obstruction](../Erdos708/LinkObstruction.lean) | FORMALLY VERIFIED | Matching every feasible moment precludes a local binary slack sandwich on this link. |
| [Exact-budget lift](../Erdos708/BudgetBoundary.lean) | FORMALLY VERIFIED | Theorem 1, equations (2) and (3), including the empty coefficient and exact feasible equality. Arithmetic boundary frequency remains unverified. |
| [Higher-rank and exceptional-shift covering](../reports/01-coverings) | UNVERIFIED | General bounded and growing ranks, four-prime local lemma, rank three, joint $33/200$ threshold, composite divisor transport and almost-all shifts. Factor split and collision estimates alone do not establish these conclusions. |
| [Dense refinements](../reports/02-density) | PARTIALLY VERIFIED | [Canonical cap and residual objective identities](../Erdos708/LowMomentCompletion.lean), [cap equality](../Erdos708/PairAndIsolation.lean) and [numeric heavy-mass threshold](../Erdos708/FiniteCompensation.lean) are checked. The remaining heavy-optimum estimates, profile transfer, dense reserve, terminal cofactor compression and synthesis beyond the proved regimes remain. |
| [Sparse and fixed-gap transfer](../reports/03-transfer) | UNVERIFIED | Adaptive square-root and second-maximum estimates, significant-rank separation, ordered anchors, short-bank and mixed-anchor compensation, fixed-gap inverse bound. |
| [Prefix and template methods](../reports/03-transfer) | PARTIALLY VERIFIED | [Pointwise forest inequalities and cycle obstruction](../Erdos708/FiniteCompensation.lean) are checked. Stopping and relative prefixes, asymptotic exact antichain transfer, gap removal, arithmetic joint load transfer and logarithmic templates remain. |
| [Moment certificates](../reports/04-certificates) | PARTIALLY VERIFIED | [Low-moment completion and high-only equivalence](../Erdos708/LowMomentCompletion.lean), [binary and diagonal finite obstructions](../Erdos708/FiniteObstructions.lean), and [threshold and fourth-difference obstructions](../Erdos708/ThresholdObstructions.lean) are checked. Unboxed duality, uniform projection, binary certificate construction, full high-moment cone and four-factor source bound remain. |
| [Compensation certificates](../reports/04-certificates) | PARTIALLY VERIFIED | [Pointwise pair correction and isolation repair](../Erdos708/PairAndIsolation.lean) and [pair estimates](../Erdos708/FiniteCompensation.lean) are checked. Full arithmetic comparison, overlap gluing, XOR low-load compensation and the remaining canonical obstruction arguments remain. |
| [Abstract product obstruction, §4.3](../reports/05-global/erdos708-stage4-joint-threshold-duality.md#L118) | FORMALLY VERIFIED | [The interpolated hinge exceeds $10^{13}$](../Erdos708/AbstractObstruction.lean) while every target minorant has value at most $0.9$. No positive feasible mask law realizes these moments. The example concerns abstract labels only. |
| [Signed and global certificates](../reports/05-global) | PARTIALLY VERIFIED | [Finite convex-order obstruction](../Erdos708/ThresholdObstructions.lean), [two-group source hinge](../Erdos708/FiniteCompensation.lean) and [finite deletion/reserve calculations](../Erdos708/FiniteObstructions.lean) are checked. Full arithmetic transfer, signed-measure estimates, mixed and higher-order certificates, laminar lifting, decomposition rigidity and remaining arithmetic counterexamples remain. |
| [Inequality (11)](../reports/05-global/erdos708-stage4-joint-threshold-duality.md#L163) and [universal coefficient two](../README.md) | OPEN | No universal proof is claimed. |

This is a result-level guide across the five report directories. Rows can group multiple theorems and overlap with milestones. They cannot be summed to count distinct mathematical assertions. Historical endpoint checks and computational experiments are excluded from the proof totals for research targets.

The five-label order and rank-eight top-only obstructions in moment projection §4 are now [kernel-checked](../Erdos708/LinkObstruction.lean) at [a5511b4](https://github.com/redlydi/Erdos708-Research/actions/runs/49091455859). The uniform projection theorem and full arithmetic transfer remain separate.

The [full build and axiom audit at 11251ca](https://github.com/redlydi/Erdos708-Research/actions/runs/49092120537) verified 28 additional public declarations. The detailed per-report index retains all unverified applications and distinguishes finite obstructions from the original general families.

[Discounted valuation duality and price truncation](../Erdos708/DiscountedLP.lean) are now kernel-checked ([CI](https://github.com/redlydi/Erdos708-Research/actions/runs/49092584520)); the residual arithmetic transfer remains unverified.

## Additional independently audited components (13 December 2026)

The scoped kernel and transitive dependency audit at `6e25d06` accepted 38 new declarations ([CI, scoped audit step](https://github.com/redlydi/Erdos708-Research/actions/runs/49094538354)). The aggregate build at that commit failed in independent modules; the scoped result does not certify the entire branch. These are component proofs, not upgrades of the original 15 research targets. See the [report index](report-coverage.md) for precise remaining obligations.

- [XOR obstructions](../Erdos708/XorObstructions.lean), [XOR and trigger bounds](../Erdos708/XorAndTriggerBounds.lean), [XOR certificate core](../Erdos708/XorCertificateCore.lean): exact rational witnesses, critical suffix and finite inequalities with their explicit inputs.
- [Grouped and bank bounds](../Erdos708/GroupAndBankBounds.lean): finite Hall estimates, prime-bank minimum, numerical local-lemma criteria.
- [Dense and rare payments](../Erdos708/DenseAndRarePayments.lean): mixed triple, rare payment identities and triangle LP gap.

The [mixed-anchor finite reductions](../Erdos708/MixedAnchorReduction.lean) also passed the scoped audit at `b5aad0b` ([CI](https://github.com/redlydi/Erdos708-Research/actions/runs/49094594442)). Their asymptotic applications remain incomplete.

### Full build restored

[Central separation](../Erdos708/CentralSeparation.lean) and [reciprocal covariance payment](../Erdos708/CovariancePayment.lean) passed the complete build, axiom and dependency audit with all 366 public declarations at `9683481` ([CI](https://github.com/redlydi/Erdos708-Research/actions/runs/49095631100)). The arithmetic/asymptotic applications remain separate obligations.

## New finite signed-transfer components

[Stage4Sandwich](../Erdos708/Stage4Sandwich.lean) establishes the finite lower/upper polynomial sandwich and the exact width and coefficient estimates of Lemma 1, §2 of the signed-transfer report. Five declarations passed an independent kernel and dependency audit ([CI](https://github.com/redlydi/Erdos708-Research/actions/runs/49096595131)); the full build of that commit failed in other modules. The remaining arithmetic band application and projection obstruction are not discharged.

## Further scoped results

[Joint-cover numerical margins](../Erdos708/JointCoverConstants.lean), [finite signed transfer and variance](../Erdos708/FiniteSignedTransfer.lean), and [stopping-prefix structure](../Erdos708/StoppingPrefix.lean) passed the [scoped kernel and dependency audit](https://github.com/redlydi/Erdos708-Research/actions/runs/49097484715). The full branch build at that commit failed in AnchoredOverlap. Integral and asymptotic applications are not certified by these finite components.

[Anchored overlap finite gluing and layer payment](../Erdos708/AnchoredOverlap.lean) passed the [scoped kernel and dependency audit](https://github.com/redlydi/Erdos708-Research/actions/runs/49097708995). Arithmetic certificate construction and transfer remain separate.


### December 13: finite Stage 4 and rank components

The [full 400-declaration build](https://github.com/redlydi/Erdos708-Research/actions/runs/49098011933) verifies the finite sandwich, exact joint-cover constants, signed transfer identities and weighted reserve, anchored overlap gluing, stopping prefixes and significant-rank finite configuration. These certify finite components, not the full asymptotic report groups. See [coverage](report-coverage.md) for remaining inputs.

The [403-declaration full build and audit](https://github.com/redlydi/Erdos708-Research/actions/runs/49098649298) verifies [Stage4Arithmetic](../Erdos708/Stage4Arithmetic.lean): prime-mask identification, canonical width, and the unnormalized arithmetic form of signed-transfer Theorem 1 (2). The full signed-band report group remains partial.

[Lean CI #282](https://github.com/redlydi/Erdos708-Research/actions/runs/49101516268) at `c77bd74` verified all eight [CoverageCompletion](../Erdos708/CoverageCompletion.lean) declarations: the rank-three pointwise indicators and explicit obstruction arithmetic, Euler product loss, exact fixed-gap offset identities and scalar split, and aggregate hinge reserve. Gap removal and fixed-gap inverse groups now have checked components; neither asymptotic theorem is complete. Selected target statuses are unchanged.

The independent-module scoped kernel/axiom audit in [Lean CI #292](https://github.com/redlydi/Erdos708-Research/actions/runs/49102132026) at `c50308d` verified all twelve [IndependentCoverage](../Erdos708/IndependentCoverage.lean) declarations. The complete build of that revision failed in separate modules, so this is scoped evidence, not a full-build success. The root-deficit and logarithmic-template groups now have finite checked components. No selected research target is promoted.

[Lean CI #294](https://github.com/redlydi/Erdos708-Research/actions/runs/49102236198) at `13064f2` independently audited the five [AnchorPaymentCompletion](../Erdos708/AnchorPaymentCompletion.lean) declarations. The finite hypergraph payment is verified without assuming a sieve estimate; the full theorem still needs that input. The aggregate workflow failed in a separate module. The latest report status remains partial.

[Lean CI #298](https://github.com/redlydi/Erdos708-Research/actions/runs/49102381379) at `6ddc128` independently checked [HyperforestCompletion](../Erdos708/HyperforestCompletion.lean), including the full fractional hinge implication and its converse (Decomposition Rigidity Theorem 3, equation (5)). The separate weighted certificate assembly still needs evidence; the overall workflow failed in that module at this revision.

[Full Lean CI #306](https://github.com/redlydi/Erdos708-Research/actions/runs/49102776564) verified all 435 declarations including the finite weighted hyperforest certificate and normalized four-label source theorem. Both report groups remain partial because their wider arithmetic applications and other results are not covered.

## Remaining finite transfer audit

[Lean CI #322](https://github.com/redlydi/Erdos708-Research/actions/runs/49104462304) independently built and audited all 12 declarations in [RemainingFiniteTransfer](../Erdos708/RemainingFiniteTransfer.lean) at `bc239ea`. The full build failed in separate dense-PDF and short-sieve modules; the exact audited proof blob is unchanged. 447 declarations now have kernel evidence of 464 registered. Five previously unverified report groups move to partial coverage; no complete report group or selected analytic target is promoted. The exact same-profile pair-bank identity advances the anchor target. The last successful full build is still the 435-declaration checkpoint.

## Dense PDF scoped audit

[Lean CI #326](https://github.com/redlydi/Erdos708-Research/actions/runs/49104713834) built and independently audited all ten DensePdfCompletion declarations, with unchanged proof blob from `9a25b6d`. All six formerly unverified report groups now have checked components. No whole group or priority analytic target is promoted. 457 of 464 registered declarations have kernel evidence. The aggregate failed in older revisions of the separate sieve modules; the last fully successful checkpoint remains 435 declarations.

## Short sieve scoped audit

[Lean CI #330](https://github.com/redlydi/Erdos708-Research/actions/runs/49104854386) independently built and audited all four ShortSieveCompletion declarations at `52d1baa`, including exact anchor and full-atom quotient identification and the finite Selberg square upper bound. The aggregate failed in the separate Selberg diagonalization module. 461 of 464 declarations have evidence; no full report group or priority analytic target promoted.

## Finite inputs for joint thresholds and slow density (pending)

Five candidates transcribe the marked independent Laplace product, exponential-moment bound and hinge tail estimate of Joint Threshold §3, and the common-root short-intersection coprimality and relative forbidden-bank estimate of Slow Density §§6,8. The latter bank estimate is explicitly conditional on the arithmetic sieve counts. These do not construct a Poisson process or establish the missing marked measure convergence, and do not complete either asymptotic target.

## Stage 2: successful 464-declaration aggregate checkpoint

[Lean CI #340](https://github.com/redlydi/Erdos708-Research/actions/runs/49105421967) at `bb73724` completed the entire build, axiom and dependency audit and 85-row coverage check. The three Selberg diagonal declarations have standard axiom lists and an unchanged proof blob. Subsequent CI #344 failed only in AnalyticFiniteInputs, because a complement-product binder did not enclose its integrand. Corrected both statements to match the original Bernoulli formula. Five candidates remain pending. No complete group promoted.

## Stage 2: 469-declaration full build restored

[Lean CI #346](https://github.com/redlydi/Erdos708-Research/actions/runs/49106453845) and [#348](https://github.com/redlydi/Erdos708-Research/actions/runs/49106592005) completed the full build, axiom and transitive dependency audit, and coverage check. The corrected AnalyticFiniteInputs module has five new confirmed declarations and unchanged blob. The original 469-declaration checkpoint is now fully verified. 12 subsequent candidates await evidence. No report group promoted; the three analytic targets remain partial.

## Stage 2: Boolean augmentation scoped audit

[Lean CI #364](https://github.com/redlydi/Erdos708-Research/actions/runs/49107748026) built and audited the three BooleanLowAugmentation declarations at `947c9f0`; the module blob is unchanged. All three use only the standard three Lean axioms. The same run failed in separate ExactFarkas and SelbergWeights modules. Their latest corrections are committed but not yet certified. The register now has 472 verified of 485 declarations, including 469 from the last successful full build and three with scoped evidence. No group has been promoted. The original 54 incomplete rows remain. The stage 2 queue's transitive counts refer to the successful 469-declaration artifact, supplemented by the separately audited Boolean roots.

## Stage 2: 40th complete report group

[Full Lean CI #708](https://github.com/redlydi/Erdos708-Research/actions/runs/49294411387) verified all 595 declarations, including [Theorem 5 and Corollary 6.1](../Erdos708/ProfileCompletion.lean), the [uniform analytic bounds](../Erdos708/ProfileGrowth.lean), and [Theorem 4](../Erdos708/ObstructionTransport.lean). The interval-transport §§3–5 group is fully verified in the source-aligned positive-window formulation. Coverage is 40 complete, 40 partial, 3 conditional and 2 open. The global open problems are not solved by this result.
