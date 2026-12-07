import Erdos708.Prices
import Erdos708.Problem

namespace Erdos708
open Finset
noncomputable section

/-- Weak dual bound for the weighted objective of the density and shifts
report, for any nonnegative prices on a finite set of primes. -/
theorem weighted_objective_le_tau (A : Finset ℕ) (M s : ℕ) (P : Finset ℕ) (w : ℕ → ℝ)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) (nonneg : ∀ p ∈ P, 0 ≤ w p) :
    objective A (window s M) (load P (fun b p => (b.factorization p : ℝ)) w) ≤
      (tau A (window s M) : ℝ) := by
  let I := window s M
  have posI (B : Finset ℕ) (sub : B ⊆ I) : ∀ b ∈ B, b ≠ 0 := by
    intro b hb
    have := (mem_Ioc.mp (sub hb)).1
    omega
  have posA : ∀ a ∈ A, a ≠ 0 := fun a ha => (bounds a ha).1.ne'
  have existsB : (sizes I (Admissible A)).Nonempty :=
    ⟨I.card, I, Finset.Subset.rfl, admissible_of_covers posA (posI I Finset.Subset.rfl)
      (fun a ha => (bounds a ha).2) (whole_window_covers s bounds), rfl⟩
  obtain ⟨B, sub, div, card⟩ := Nat.sInf_mem existsB
  have valuations := (Nat.factorization_le_iff_dvd
    (Finset.prod_ne_zero_iff.mpr posA) (Finset.prod_ne_zero_iff.mpr (posI B sub))).mpr div
  let X := load P (fun (b : ℕ) p => (b.factorization p : ℝ)) w
  have weighted : (∑ a ∈ A, X a) ≤ ∑ b ∈ B, X b := by
    unfold X load
    rw [sum_comm (s := A), sum_comm (s := B)]
    apply sum_le_sum
    intro p hp
    simp_rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (nonneg p hp)
    have h := valuations p
    rw [Nat.factorization_prod posA, Nat.factorization_prod (posI B sub),
      Finsupp.finset_sum_apply, Finsupp.finset_sum_apply] at h
    exact_mod_cast h
  have penalty : (∑ b ∈ B, max (X b-1) 0) ≤ ∑ b ∈ I, max (X b-1) 0 :=
    sum_le_sum_of_subset_of_nonneg sub fun b _ _ => le_max_right _ _
  have bound : (∑ b ∈ B, X b) ≤ (B.card : ℝ) + ∑ b ∈ B, max (X b-1) 0 := by
    rw [show (B.card : ℝ) = ∑ _ ∈ B, (1 : ℝ) by simp, ← sum_add_distrib]
    apply sum_le_sum
    intro b _
    have := le_max_left (X b-1) (0 : ℝ)
    linarith
  change _ ≤ (tau A I : ℝ)
  rw [tau, ← card]
  unfold objective
  change (∑ a ∈ A, X a) - (∑ b ∈ I, max (X b-1) 0) ≤ (B.card : ℝ)
  linarith

end
end Erdos708
