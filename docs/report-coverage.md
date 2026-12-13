# Verification by report

Each row covers the named result or group only. Shared lemmas appear under more than one report. The counts describe rows, not independent theorems. Open questions outside these reports are tracked in the [target register](../formal/targets.json).

A proof link on a partial row covers only a component. A conditional row links a checked implication and lists the inputs still required for the application. An unverified row makes no judgment about the written proof.

4 conditionally verified · 28 formally verified · 2 open · 11 partially verified · 40 unverified

## 01-coverings

| Report and location | Result | Status | Proofs and limits |
|---|---|---|---|
| [REPORT](../reports/01-coverings/REPORT.md) §1 | Grouped Hall criterion after reservation | FORMALLY VERIFIED | [GroupedHall](../Erdos708/GroupedHall.lean) |
| [REPORT](../reports/01-coverings/REPORT.md) §§1–4 | Bounded cofactor groups and joint placement. Cycle deletion and support-width bounds | UNVERIFIED | Uniform Hall slack for semiprime families, the acyclic placement argument and chain decomposition remain. |
| [bounded prime factors](../reports/01-coverings/bounded-prime-factors.md) §2 | Greedy factor splitting, shared-prime LCM and composite size | FORMALLY VERIFIED | [Factors](../Erdos708/Factors.lean) |
| [bounded prime factors](../reports/01-coverings/bounded-prime-factors.md) §§3–6 | Fixed prime-factor rank | PARTIALLY VERIFIED | [Factors](../Erdos708/Factors.lean) Still need the uniform few-factor count, conflict sum and local lemma application. |
| [interval transport](../reports/01-coverings/erdos708-interval-transport.md) §2 | Completion via deficits | FORMALLY VERIFIED | [Deficit](../Erdos708/Deficit.lean) |
| [interval transport](../reports/01-coverings/erdos708-interval-transport.md) §§3–5 | Composite placement, obstruction and almost-all shifts | UNVERIFIED | The simultaneous placement and exceptional-shift estimates remain. |
| [joint cover 33 200](../reports/01-coverings/erdos708-joint-cover-33-200.md) §§3–7,10 | Joint covering at exponent 33/200 | UNVERIFIED | The two target certificates, source balance and extension frequencies have no combined Lean proof. |
| [power level cover](../reports/01-coverings/erdos708-power-level-cover.md) §1 | Prime-power deficit formula | FORMALLY VERIFIED | [Deficit](../Erdos708/Deficit.lean) |
| [power level cover](../reports/01-coverings/erdos708-power-level-cover.md) §§1–6 | Large-M cover and cubic case | FORMALLY VERIFIED | [SignedWindow](../Erdos708/SignedWindow.lean) |
| [power level cover](../reports/01-coverings/erdos708-power-level-cover.md) §§7–8 | Lower growth regimes and separation of level coverage from product divisibility | UNVERIFIED | The obstruction and separation examples need independent source matches. |
| [rank three 2026 11 27](../reports/01-coverings/erdos708-rank-three-2026-11-27.md) §§2–5 | Rank-three certificate and transfer | PARTIALLY VERIFIED | [ProductLP](../Erdos708/ProductLP.lean) The LP foundation does not verify the three-label certificate or its mean transfer. |
| [four prime lll](../reports/01-coverings/four-prime-lll.md) §§1–3 | Four-prime local lemma | UNVERIFIED | The kernel graph, actual intersection criterion and four-prime application remain. |
| [group deficit and repair](../reports/01-coverings/group-deficit-and-repair.md) §1 | Two-block estimates shared with the bounded-rank report | FORMALLY VERIFIED | [Factors](../Erdos708/Factors.lean) |
| [group deficit and repair](../reports/01-coverings/group-deficit-and-repair.md) §§2–5 | Group loss, independent-assignment counterexample and composite repair | UNVERIFIED | A deficit formula alone does not give the group loss bound or its counterexample. |
| [growing prime factors](../reports/01-coverings/growing-prime-factors.md) §§2–6 | Growing ranks and exceptional high-rank rows | PARTIALLY VERIFIED | [Factors](../Erdos708/Factors.lean) The uniform arithmetic count and conflict estimates with variable rank remain. |
## 02-density

| Report and location | Result | Status | Proofs and limits |
|---|---|---|---|
| [Erdos708 report 2026 11 26](../reports/02-density/Erdos708-report-2026-11-26.pdf) PDF pp. 1–11 | Explicit dense band, price localization and 4/3 audit | UNVERIFIED | The asymptotic dense extension does not certify the numerical constants in this PDF. |
| [density and shifts](../reports/02-density/erdos708-density-and-shifts.md) §§1–2 | Strict dense extension | FORMALLY VERIFIED | [PrimeBand](../Erdos708/PrimeBand.lean) |
| [density and shifts](../reports/02-density/erdos708-density-and-shifts.md) §3 | Polynomial endpoint and period shifts | FORMALLY VERIFIED | [PolynomialShift](../Erdos708/PolynomialShift.lean) |
| [density and shifts](../reports/02-density/erdos708-density-and-shifts.md) LP | Product LP duality and rounding | FORMALLY VERIFIED | [ProductLP](../Erdos708/ProductLP.lean) [ProductRounding](../Erdos708/ProductRounding.lean) |
| [global synthesis](../reports/02-density/erdos708-global-synthesis.md) §§3–9 | Joint relative comparison, compensation regimes and quantitative inverse theorem | UNVERIFIED | The relative comparison, rough-rank deletion and counterexamples need proofs in their stated regimes. |
| [residue certificates](../reports/02-density/erdos708-residue-certificates.md) §1 | Arithmetic shift certificates | FORMALLY VERIFIED | [ResidueAsymptotic](../Erdos708/ResidueAsymptotic.lean) |
| [residue certificates](../reports/02-density/erdos708-residue-certificates.md) §2 | Stability and square-root consequence | FORMALLY VERIFIED | [WeightedStabilityProof](../Erdos708/WeightedStabilityProof.lean) |
| [residue certificates](../reports/02-density/erdos708-residue-certificates.md) §2 | Overlapping tests | FORMALLY VERIFIED | [Overlap](../Erdos708/Overlap.lean) |
| [erdos708_dense_reserve](../reports/02-density/erdos708_dense_reserve.md) §§3–7,9 | Dense reserve, integer matching and mixed triples | UNVERIFIED | The per-row savings, almost-permutation matching and explicit exponent remain. |
| [erdos708_heavy_optima](../reports/02-density/erdos708_heavy_optima.md) §2 | Price reduction and demand for a heavy prime | FORMALLY VERIFIED | [Prices](../Erdos708/Prices.lean) [HeavyDemand](../Erdos708/HeavyDemand.lean) |
| [erdos708_heavy_optima](../reports/02-density/erdos708_heavy_optima.md) §§1,3–5 | Heavy reciprocal mass, sharpness examples and quantile estimate | PARTIALLY VERIFIED | [Prices](../Erdos708/Prices.lean) [HeavyDemand](../Erdos708/HeavyDemand.lean) The higher moment bounds and extremal examples remain. |
| [erdos708_profile_compensation](../reports/02-density/erdos708_profile_compensation.md) §1 (2) | Budget saving at an attained discounted minimum | FORMALLY VERIFIED | [HeavyDemand](../Erdos708/HeavyDemand.lean) |
| [erdos708_profile_compensation](../reports/02-density/erdos708_profile_compensation.md) §§1–5,7 | Residual dual decomposition, compensation and its limitation | UNVERIFIED | Discounted LP duality, profile transfer and the counterexample remain. |
| [erdos708_terminal_synthesis](../reports/02-density/erdos708_terminal_synthesis.md) §§2–7 | Terminal cofactor compression, gluing and mixed residual | UNVERIFIED | Cofactor compression and its limits do not follow from prime-power rounding. |
## 03-transfer

| Report and location | Result | Status | Proofs and limits |
|---|---|---|---|
| [anchor family transfer](../reports/03-transfer/erdos708-anchor-family-transfer.md) §2 (3) | Uniform asymptotic sieve at the long threshold | FORMALLY VERIFIED | [AnchorSieve](../Erdos708/AnchorSieve.lean) [LongSieve](../Erdos708/LongSieve.lean) |
| [anchor family transfer](../reports/03-transfer/erdos708-anchor-family-transfer.md) §3 Lemma 3 | Rank pruning and negligible omitted load | FORMALLY VERIFIED | [AnchorRank](../Erdos708/AnchorRank.lean) [AnchorLoss](../Erdos708/AnchorLoss.lean) |
| [anchor family transfer](../reports/03-transfer/erdos708-anchor-family-transfer.md) §4 (8) | Finite transfer from single and pair counts | CONDITIONALLY VERIFIED | [AnchorFamilies](../Erdos708/AnchorFamilies.lean) Assumes the single-bank lower bound and long-pair upper bound for the actual banks. |
| [anchor family transfer](../reports/03-transfer/erdos708-anchor-family-transfer.md) §§2–4 | Theorem 4 for exact profiles | PARTIALLY VERIFIED | [AnchorBank](../Erdos708/AnchorBank.lean) [AnchorFamilies](../Erdos708/AnchorFamilies.lean) Need upper sieve (2) at H ≥ U and exact-profile quotient identities. The singleton estimate uses the residual witness. |
| [anchor family transfer](../reports/03-transfer/erdos708-anchor-family-transfer.md) §§3,5–9 | Residual tail, rooted compensation, weighted hypergraph and localization | UNVERIFIED | The conditional tail (5) requires (2). The penalty, hypergraph and two-prime obstruction remain separate. |
| [capped prime power atoms](../reports/03-transfer/erdos708-capped-prime-power-atoms.md) §2 | Capping by prime | FORMALLY VERIFIED | [Cap](../Erdos708/Cap.lean) |
| [capped prime power atoms](../reports/03-transfer/erdos708-capped-prime-power-atoms.md) §§3–11 | Full-atom transfer | UNVERIFIED | The exact atom sieve, root family, rare exclusions and hinge comparison remain. |
| [density adaptive square root](../reports/03-transfer/erdos708-density-adaptive-square-root.md) §§1–9 | Density-adaptive square-root transfer | UNVERIFIED | Need uniform profile counts, pool separation, second-maximum and family payments. |
| [exact prefix antichain](../reports/03-transfer/erdos708-exact-prefix-antichain.md) §3 | Finite layer comparison for exact prefixes | CONDITIONALLY VERIFIED | [PrefixTransfer](../Erdos708/PrefixTransfer.lean) Requires source coverage, pairwise disjoint target banks, target threshold membership and a common relative count factor at every level. |
| [exact prefix antichain](../reports/03-transfer/erdos708-exact-prefix-antichain.md) §§2–4 | Exact-prefix asymptotic transfer and residual | PARTIALLY VERIFIED | [PrefixTransfer](../Erdos708/PrefixTransfer.lean) Need the relative bank sieve, shortest-prefix construction, negligible error and saturated contribution. |
| [gap removal](../reports/03-transfer/erdos708-gap-removal.md) §§3–10 | Gap removal | UNVERIFIED | One-sided sieve comparison, smooth reserve, fixed-rank comparison and the negative example remain. |
| [joint load transfer](../reports/03-transfer/erdos708-joint-load-transfer.md) §§2–6 | Joint load transfer A–D and obstruction | UNVERIFIED | The expanded core, incremental penalty, anchor and forest transfers need separate proofs. |
| [logarithmic template transfer](../reports/03-transfer/erdos708-logarithmic-template-transfer.md) §§2–9,11 | Logarithmic templates | UNVERIFIED | The split, rare-prefix sieve, template comparison and support refinement remain. |
| [mixed anchor compensation](../reports/03-transfer/erdos708-mixed-anchor-compensation.md) §§1–9 | Mixed anchors and compensation | UNVERIFIED | The counterexample, mixed conditional tail, two-block lemma and rank elimination remain. |
| [relative prefix compression](../reports/03-transfer/erdos708-relative-prefix-compression.md) §§2–7 | Relative prefix compression | UNVERIFIED | Multiplicative compression, mixed-rank bound, extended range and counterexamples remain. |
| [rooted short bank transfer](../reports/03-transfer/erdos708-rooted-short-bank-transfer.md) §§1–4 | Rooted short banks | UNVERIFIED | Adaptive sieve, actual penalty, logarithmic consequence and comparison obstruction remain. |
| [second maximum payment](../reports/03-transfer/erdos708-second-maximum-payment.md) §§2–8 | Second-maximum payment | UNVERIFIED | Need relative counts and simultaneous payments from the three budgets. |
| [significant rank separation](../reports/03-transfer/erdos708-significant-rank-separation.md) §§2–8,10 | Significant-rank separation | UNVERIFIED | The significant and total rank bounds, rare separation, fixed-power compression and price tail remain. |
| [slow density and fixed gap](../reports/03-transfer/erdos708-slow-density-and-fixed-gap.md) §2 | Capped mean and subset entropy for finite cutoffs | FORMALLY VERIFIED | [CappedMoments](../Erdos708/CappedMoments.lean) |
| [slow density and fixed gap](../reports/03-transfer/erdos708-slow-density-and-fixed-gap.md) §§3–8,11 | Slowly vanishing density | PARTIALLY VERIFIED | [CappedMoments](../Erdos708/CappedMoments.lean) Need the distinct sieve scale with relative error O(B⁻⁹⁰), saturated profiles, rare pools, rank pruning and ordered boundary terms. |
| [slow density and fixed gap](../reports/03-transfer/erdos708-slow-density-and-fixed-gap.md) §§9–11 | Fixed-gap price floor and inverse theorem | UNVERIFIED | The diffuse-price reduction and second-largest-prime inverse estimate remain. |
| [stopping prefix transfer](../reports/03-transfer/erdos708-stopping-prefix-transfer.md) §§2–5 | Stopping-prefix comparison | UNVERIFIED | Threshold-dependent exclusions require their own integral estimate. The fixed-family calculation is insufficient. |
## 04-certificates

| Report and location | Result | Status | Proofs and limits |
|---|---|---|---|
| [dense signed four factor](../reports/04-certificates/erdos708-dense-signed-four-factor.md) §2 Lemma 1 | Signed marginal target inequality, arbitrary target rank | FORMALLY VERIFIED | [SignedMarginal](../Erdos708/SignedMarginal.lean) |
| [dense signed four factor](../reports/04-certificates/erdos708-dense-signed-four-factor.md) §§3–6 | Four-factor source comparison and inverse localization | PARTIALLY VERIFIED | [SignedMarginal](../Erdos708/SignedMarginal.lean) The source inequality, uniform arithmetic transfer, five-factor term and obstruction still need Lean proofs. |
| [dense signed four factor](../reports/04-certificates/erdos708-dense-signed-four-factor.md) §7 | General feasible-monomial existence conjecture | OPEN | Open in the report. |
| [feasible monomial moment duality](../reports/04-certificates/erdos708-feasible-monomial-moment-duality.md) §1 Proposition 1 | Automatic norm bound for feasible certificates | FORMALLY VERIFIED | [CertificateBounds](../Erdos708/CertificateBounds.lean) |
| [feasible monomial moment duality](../reports/04-certificates/erdos708-feasible-monomial-moment-duality.md) §§2–6 | Exact unboxed duality, ordered union sieves, binary and mixed certificates | UNVERIFIED | The converse via Farkas, ordered stopping parity, mixed case and marginal obstruction remain. |
| [global high moment cone](../reports/04-certificates/erdos708-global-high-moment-cone.md) §2 Theorem 1 | High-only equivalence | PARTIALLY VERIFIED | [CertificateBounds](../Erdos708/CertificateBounds.lean) The low coefficients vanish. Simultaneous correction of low moments and the unboxed converse remain. |
| [global high moment cone](../reports/04-certificates/erdos708-global-high-moment-cone.md) §§3–4 | Low-face augmentation, global cone and ratio optimum | UNVERIFIED | Need completion with unchanged high discrepancies and exact source inversion. |
| [global high moment cone](../reports/04-certificates/erdos708-global-high-moment-cone.md) §5 Theorem 3 | Global gluing with bounded interface weight | FORMALLY VERIFIED | [GlobalGluing](../Erdos708/GlobalGluing.lean) |
| [global high moment cone](../reports/04-certificates/erdos708-global-high-moment-cone.md) §§6–8 | Binary, fixed-order and diagonal obstructions | UNVERIFIED | The separate extremal constructions have no Lean matches. |
| [interaction repair and canonical obstruction](../reports/04-certificates/erdos708-interaction-repair-and-canonical-obstruction.md) §§2–6 | Isolation, pair repair and canonical obstructions | UNVERIFIED | The simultaneous repair, pair formula, arithmetic comparison and both failure examples remain. |
| [moment projection and fractional variance](../reports/04-certificates/erdos708-moment-projection-and-fractional-variance.md) §§2–3 | Uniform projection, free blocks and marginal lift | PARTIALLY VERIFIED | [CertificateBounds](../Erdos708/CertificateBounds.lean) Inversion alone does not supply alternating projection signs or the good-link construction. |
| [moment projection and fractional variance](../reports/04-certificates/erdos708-moment-projection-and-fractional-variance.md) §3 (13) | Robust comparison from a boxed certificate | CONDITIONALLY VERIFIED | [RobustComparison](../Erdos708/RobustComparison.lean) Requires the pointwise target bound and source bound with residual (10), and the coefficient bound. |
| [moment projection and fractional variance](../reports/04-certificates/erdos708-moment-projection-and-fractional-variance.md) §4 | Six-label binary slack-pair obstruction | FORMALLY VERIFIED | [LinkObstruction](../Erdos708/LinkObstruction.lean) |
| [moment projection and fractional variance](../reports/04-certificates/erdos708-moment-projection-and-fractional-variance.md) §4 | Five-label order and rank-eight top-only obstructions | UNVERIFIED | These are different examples from the six-label moment witness. |
| [moment projection and fractional variance](../reports/04-certificates/erdos708-moment-projection-and-fractional-variance.md) §5 (14) | Fractional variance inequality in product form | FORMALLY VERIFIED | [FractionalVariance](../Erdos708/FractionalVariance.lean) |
| [moment projection and fractional variance](../reports/04-certificates/erdos708-moment-projection-and-fractional-variance.md) §5 Theorem 3 (17) | Variance-robust moment inequality | CONDITIONALLY VERIFIED | [RobustComparison](../Erdos708/RobustComparison.lean) Requires the boxed pointwise certificate (15)–(16) for the incidence matrices. The binary construction and rounding-to-polynomial step remain. |
| [moment projection and fractional variance](../reports/04-certificates/erdos708-moment-projection-and-fractional-variance.md) §6 | Arithmetic projection and variance consequences | UNVERIFIED | The uniform arithmetic error and inverse implication remain. |
| [overlap compensation](../reports/04-certificates/erdos708-overlap-compensation.md) §§2–7 | Anchored interpolation and overlap compensation | UNVERIFIED | The anchored uniform theorem, high-interface gluing, quadratic tax and fractional payment remain. |
| [xor compensation and low load](../reports/04-certificates/erdos708-xor-compensation-and-low-load.md) §§2–7 | XOR compensation | UNVERIFIED | The critical suffix proof, XOR residual, no-gain theorem, extremal examples and arithmetic transfer remain. |
## 05-global

| Report and location | Result | Status | Proofs and limits |
|---|---|---|---|
| [decomposition rigidity](../reports/05-global/erdos708-decomposition-rigidity.md) §§2–6 | Decomposition rigidity and cycle compensation | UNVERIFIED | The triple obstruction, giant-block bounds, hyperforest criterion and cycle payments remain. |
| [exact budget signed envelope](../reports/05-global/erdos708-exact-budget-signed-envelope.md) §2 Theorem 1 | Exact-budget lift, feasible equality, target inequality and coefficient bound | FORMALLY VERIFIED | [BudgetBoundary](../Erdos708/BudgetBoundary.lean) |
| [exact budget signed envelope](../reports/05-global/erdos708-exact-budget-signed-envelope.md) §§3–7 | Signed envelope, inverse bound and convex-order obstruction | UNVERIFIED | The boundary frequency, decorrelation and arithmetic example require separate proofs. |
| [laminar dual conditional lifting](../reports/05-global/erdos708-laminar-dual-conditional-lifting.md) §§2–7 | Laminar dual and conditional lifting | UNVERIFIED | The uncrossing, pair bound, signed obstruction, truncated complex and global lift remain. |
| [rooted half quadratic triggers](../reports/05-global/erdos708-rooted-half-quadratic-triggers.md) §1 Lemma 1 | Two-bin cost partition | FORMALLY VERIFIED | [Partition](../Erdos708/Partition.lean) |
| [rooted half quadratic triggers](../reports/05-global/erdos708-rooted-half-quadratic-triggers.md) §§2–7 | Quadratic triggers, source majorants and low-load consequences | UNVERIFIED | The polynomial sandwich, outside rank estimates, triple constraint and scalar obstruction remain. |
| [stage4 higher order](../reports/05-global/erdos708-stage4-higher-order.md) §§2–7 | Higher-order certificates | UNVERIFIED | Source and target polynomials, shared optimization and conditional residuals remain. |
| [stage4 joint threshold duality](../reports/05-global/erdos708-stage4-joint-threshold-duality.md) §2 Lemma 1 | Arithmetic moments and uniform lower hinge | FORMALLY VERIFIED | [ArithmeticMoments](../Erdos708/ArithmeticMoments.lean) [Interpolation](../Erdos708/Interpolation.lean) |
| [stage4 joint threshold duality](../reports/05-global/erdos708-stage4-joint-threshold-duality.md) §3 Theorem 1 | Joint thresholds | PARTIALLY VERIFIED | [Threshold](../Erdos708/Threshold.lean) [Interpolation](../Erdos708/Interpolation.lean) Missing marked factorial limit, ABT spacing law on the positive axis, shared marking and uniform integrability. |
| [stage4 joint threshold duality](../reports/05-global/erdos708-stage4-joint-threshold-duality.md) §§4.1–4.2 | Independent and deletion comparison obstructions | UNVERIFIED | Need the signed fourth-order and arithmetic heavy/light examples. |
| [stage4 joint threshold duality](../reports/05-global/erdos708-stage4-joint-threshold-duality.md) §4.3 | Abstract threshold gap and absence of positive feasible representation | FORMALLY VERIFIED | [AbstractObstruction](../Erdos708/AbstractObstruction.lean) |
| [stage4 joint threshold duality](../reports/05-global/erdos708-stage4-joint-threshold-duality.md) §5 Theorem 2 | Global minimax for feasible quotas | FORMALLY VERIFIED | [ProfileCriterion](../Erdos708/ProfileCriterion.lean) |
| [stage4 joint threshold duality](../reports/05-global/erdos708-stage4-joint-threshold-duality.md) §6 (11) | Universal budget inequality | OPEN | Open in the source. |
| [stage4 mixed certificates](../reports/05-global/erdos708-stage4-mixed-certificates.md) §§2–7 | Mixed signed certificates | UNVERIFIED | Unit and near-unit price minorants, signed residual estimates and transfer remain. |
| [stage4 signed transfer](../reports/05-global/erdos708-stage4-signed-transfer.md) §§2–5 | Signed band transfer | UNVERIFIED | Selected-prime certificate, augmented band and the projection obstruction remain. |
