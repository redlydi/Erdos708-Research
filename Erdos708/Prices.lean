import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Erdos708
noncomputable section
open Finset
variable {α β : Type*}

def load (P : Finset α) (v : β → α → ℝ) (w : α → ℝ) (b : β) :=
  ∑ p ∈ P, w p * v b p

def objective (A I : Finset β) (X : β → ℝ) :=
  (∑ a ∈ A, X a) - ∑ b ∈ I, max (X b - 1) 0

open scoped Classical in
/-- Heavy optima, §2 (1). For number-theoretic prices take v b p to be the
p-adic valuation. No independence or disjointness of A and I is used. -/
theorem lowering_prices (P : Finset α) (A I : Finset β) (v : β → α → ℝ)
    (w w' : α → ℝ) (hw : ∀ p ∈ P, w' p ≤ w p)
    (hv : ∀ b ∈ I, ∀ p ∈ P, 0 ≤ v b p) :
    (∑ p ∈ P, (w p - w' p) *
      ((∑ b ∈ I.filter (fun b => 1 ≤ load P v w' b), v b p) - ∑ a ∈ A, v a p)) ≤
      objective A I (load P v w') - objective A I (load P v w) := by
  classical
  let X := load P v w
  let Y := load P v w'
  have delta (b : β) : (∑ p ∈ P, (w p - w' p) * v b p) = X b - Y b := by
    simp [X, Y, load, sub_mul, Finset.sum_sub_distrib]
  have totals (S : Finset β) :
      (∑ p ∈ P, (w p - w' p) * ∑ b ∈ S, v b p) = ∑ b ∈ S, (X b - Y b) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => delta b
  have monotone (b) (hb : b ∈ I) : Y b ≤ X b :=
    Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hw p hp) (hv b hb p hp)
  have pay : (∑ b ∈ I.filter (fun b => 1 ≤ Y b), (X b - Y b)) ≤
      ∑ b ∈ I, (max (X b - 1) 0 - max (Y b - 1) 0) := by
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro b hb
    have le := monotone b hb
    split_ifs with h
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      linarith
    · exact sub_nonneg.mpr (max_le_max_right _ (sub_le_sub_right le _))
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, totals, totals]
  change _ ≤ ((∑ b ∈ A, Y b) - ∑ b ∈ I, max (Y b - 1) 0) -
    ((∑ b ∈ A, X b) - ∑ b ∈ I, max (X b - 1) 0)
  rw [Finset.sum_sub_distrib] at pay
  rw [Finset.sum_sub_distrib A]
  linarith

end
end Erdos708
