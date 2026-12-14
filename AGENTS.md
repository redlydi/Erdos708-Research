# Formal verification scope

For this branch, the exclusive task is to verify existing written proofs from the original 46 reports under reports/. Do not modify original mathematical statements or extend the research.

- Read the exact source statement and its written proof before working on a result. Preserve hypotheses, quantifiers, constants, conclusions and scope.
- Follow the written proof as literally as practical. Use the pinned Mathlib results and existing verified declarations for known facts. Introduce helper lemmas only when needed by an original result. Do not optimize bounds, generalize, formulate new conjectures, or develop alternative proofs unless essential. Record any necessary departure from the written proof.
- If a substantial mathematical gap is found, document the original source, location, missing inference and reason; mark the affected result appropriately and move on. A tactic failure is not a mathematical gap.
- Report completed original theorems and named results, not numbers of Lean declarations, lines, commits, or auxiliary steps. Distinguish theorem-level verification from verification of the particular written proof; never count a component as a completed theorem. Coverage group counts are not theorem counts.
- Promote only exact statements with actual kernel and allowed-axiom evidence. Do not weaken statements, add unproved assumptions, or claim full coverage from a partial check.
- Preserve the two open research problems as open; do not pursue them on this branch. No merge or force push.
