# Formal verification checkpoint

Baseline: PR #2 merged at 1aa9c5f. The 614 source entries in docs/claims.json include 149 status rows, 176 labelled passages and 289 candidate assertions. formal/intake.json points back to each original record. Duplicate links require identical file content and line number. Semantic duplicates, unnamed steps and dependencies across reports still need manual review. Counts of distinct mathematical claims across the corpus remain undetermined.

The historical Window files are byte-identical. Dense708 contains arithmetic endpoint certificates and two general inequalities. The original source files are preserved under archive/sources. Neither collection establishes the asymptotic dense theorem.

## Local kernel replay and build notes

Lean 4.19.0 accepted both distinct historical modules. In the first Mathlib run, the runner accepted the pathwise hinge identity (joint-threshold report, equation 5). The original cache command used filenames relative to the dependency checkout; the project-level command requires dotted module names. The covering proof was revised after the runner exposed an unexpanded cardinality and an ambiguous supremum function. The rooted-half partition proof uses insertion into the lighter bin, tracking every nonempty subset of either bin.

The local Cloud proxy returned HTTP 403 for the Azure Mathlib binary cache. The GitHub runner can access it. Local source builds may take longer. Use the module names in the workflow for targeted cache retrieval.

## Continuation from PR #3

The last failure at e41cf1a concerned the two directions of set equality in H_deficit_formula. Explicit witnesses resolved it. Clean CI subsequently verified the full minimum-deficit identity, the price-lowering inequality and the bounded-factor split, LCM, cube and multiplicity results. The working branch also contains the shift-period argument and a reserved-point proof of the coefficient-two bound for inputs with at most two distinct prime divisors per element.
