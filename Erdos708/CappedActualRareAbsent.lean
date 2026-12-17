import Erdos708.CappedActualAssembly

namespace Erdos708
open Finset

/-- §9: the marker bans up to the small-atom cutoff force the actual
first-rare label to be absent on a bank with exact regular valuations. -/
theorem capped_actual_first_rare_absent_bank (M U b K : ℕ) (κ : ℝ)
    (z : ℕ → ℝ) (E Q : Finset ℕ) (bp : 0 < b)
    (regular : ∀ q ∈ Q, q ∉ E ∧ b.factorization q=1)
    (banFirst : ∀ p ∈ E, p ∉ Q → p ≤ K → ¬p ∣ b)
    (banSquare : ∀ p ∈ primesTo M, p ∉ Q → p^2 ≤ K → ¬p^2 ∣ b) :
    cappedAssemblyFirstRare M U b κ (K:ℝ) z E=none := by
  classical
  have spec := capped_actual_first_rare_spec M U b κ (K:ℝ) z E
  cases eq : cappedAssemblyFirstRare M U b κ (K:ℝ) z E with
  | none => rfl
  | some e =>
      rw [eq] at spec
      obtain ⟨es,rare,bound⟩ := mem_filter.mp spec.1
      have ea : e ∈ cappedActualAtoms M b :=
        (mem_filter.mp (mem_filter.mp es).1).1
      by_cases inside : e.1 ∈ Q
      · have reg := regular e.1 inside
        have first : e.2=1 :=
          ((mem_cappedActualAtoms M b e).mp ea).2.2.symm.trans reg.2
        exact False.elim (rare.elim reg.1 (fun ne => ne first))
      · have above := capped_actual_marker_excludes_rare M b K E Q bp
          banFirst banSquare e ea inside rare
        exact False.elim ((not_lt_of_ge (by exact_mod_cast bound)) above)

end Erdos708
