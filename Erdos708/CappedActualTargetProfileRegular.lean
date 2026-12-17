import Erdos708.CappedActualAssembly

namespace Erdos708
open Finset
noncomputable section

/-- §9: the actual target first-rare price and every admitted exact
regular singleton are additive inside the truncated actual load. -/
theorem capped_actual_target_profile_regular_load (M U b : ℕ) (κ T c : ℝ)
    (z : ℕ→ℝ) (E Q : Finset ℕ) (e : Option (ℕ×ℕ))
    (price : ∀ p∈primesTo M, 0≤z p ∧ z p≤1)
    (first : cappedAssemblyFirstRare M U b κ T z E=e)
    (regular : ∀ q∈Q, q∉E ∧ (q,1)∈cappedActualSignificantAtoms M U b κ z) :
    c+cappedAssemblyRarePrice z e+Q.sum z ≤
      c+((cappedActualSignificantAtoms M U b κ z)\(cappedAssemblyLargeRareAtoms M U b κ T z E)).sum
        (cappedActualAtomPrice z) := by
  classical
  let S := cappedActualSignificantAtoms M U b κ z
  let L := cappedAssemblyLargeRareAtoms M U b κ T z E
  let R := Q.image (fun q => (q,(1:ℕ)))
  let w := cappedActualAtomPrice z
  have rq (a : ℕ×ℕ) (ar : a∈R) : a∈S\L := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ar
    obtain ⟨out,sig⟩ := regular q hq
    refine mem_sdiff.mpr ⟨sig,?_⟩
    intro al
    exact (mem_filter.mp al).2.1.elim out (fun h => h rfl)
  have prices : R.sum w=Q.sum z := by
    unfold R
    rw [sum_image (fun _ _ _ _ e => congrArg Prod.fst e)]
    apply sum_congr rfl
    intro q hq
    have qa := (mem_filter.mp (mem_filter.mp (regular q hq).2).1).1
    have pm := (mem_cappedActualAtoms M b (q,1)).mp qa
    simp only [cappedActualAtomPrice, Prod.fst, Prod.snd, Nat.cast_one, mul_one, min_eq_left (price q pm.1).2]
  have wn (a : ℕ×ℕ) (ha : a∈S\L) : 0≤w a :=
    capped_actual_atom_price_nonneg M b z (fun p hp => (price p hp).1) a
      (mem_filter.mp (mem_filter.mp (mem_sdiff.mp ha).1).1).1
  cases e with
  | none =>
    change c+0+Q.sum z≤c+(S\L).sum w
    rw [add_zero,← prices]
    exact add_le_add_left (sum_le_sum_of_subset_of_nonneg rq (fun a ha _ => wn a ha)) c
  | some a =>
    have spec := capped_actual_first_rare_spec M U b κ T z E
    rw [first] at spec
    obtain ⟨asig,arare,ale⟩ := mem_filter.mp spec.1
    have al : a∈S\L := mem_sdiff.mpr ⟨asig,fun bad => (not_lt_of_ge ale) (mem_filter.mp bad).2.2⟩
    have na : a∉R := by
      intro ar
      obtain ⟨q,hq,rfl⟩ := mem_image.mp ar
      exact arare.elim (regular q hq).1 (fun h => h rfl)
    change c+w a+Q.sum z≤c+(S\L).sum w
    rw [add_assoc,← prices,← sum_insert na]
    exact add_le_add_left
      (sum_le_sum_of_subset_of_nonneg (insert_subset al rq) (fun u hu _ => wn u hu)) c

end
end Erdos708
