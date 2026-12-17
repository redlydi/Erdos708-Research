import Erdos708.ArithmeticMoments

namespace Erdos708
open Finset

variable {ι : Type*} [DecidableEq ι]

private theorem variance_large (B : Finset ι) (w : ι → ℝ)
    (p : ∀ i ∈ B, 0 ≤ w i ∧ w i ≤ 1) (a : ℝ) (ap : 0 ≤ a) (au : a ≤ 1)
    (h : 1 ≤ a + B.sum w) :
    2*(1-a)*(∏ i ∈ B, (1-w i)) ≤ a*(1-a) + ∑ i ∈ B, w i*(1-w i) := by
  induction B using Finset.induction_on generalizing a with
  | empty =>
    simp at h
    rw [le_antisymm au h]
    simp
  | @insert i B hi ih =>
    have pb := fun j (hj : j ∈ B) => p j (mem_insert_of_mem hj)
    obtain ⟨l,u⟩ := p i (mem_insert_self _ _)
    rw [sum_insert hi] at h
    rw [prod_insert hi,sum_insert hi]
    have bound : ∏ j ∈ B, (1-w j) ≤ 1 :=
      prod_le_one (fun j hj => sub_nonneg.mpr (pb j hj).2)
        (fun j hj => sub_le_self _ (pb j hj).1)
    by_cases e : a + w i ≤ 1
    · have step := ih pb (a+w i) (by linarith) e (by linarith)
      linarith only [step,mul_le_mul_of_nonneg_left bound (mul_nonneg ap l)]
    · have nn := sum_nonneg (s := B) (f := fun j => w j*(1-w j))
        (fun j hj => mul_nonneg (pb j hj).1 (sub_nonneg.mpr (pb j hj).2))
      linarith only [nn,mul_le_mul_of_nonneg_left bound
        (mul_nonneg (sub_nonneg.mpr au) (sub_nonneg.mpr u)),
        mul_nonneg (show 0 ≤ a+w i-1 by linarith) (show 0 ≤ 2-a-w i by linarith)]

private theorem pair_error (B : Finset ι) (w : ι → ℝ)
    (p : ∀ i ∈ B, 0 ≤ w i ∧ w i ≤ 1) :
    1 - B.sum w ≤ ∏ i ∈ B, (1-w i) ∧
    2*(B.sum w - 1 + ∏ i ∈ B, (1-w i)) ≤ (B.sum w)^2 - ∑ i ∈ B, (w i)^2 := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert i B hi ih =>
    obtain ⟨l,u⟩ := p i (mem_insert_self _ _)
    obtain ⟨x,y⟩ := ih (fun j hj => p j (mem_insert_of_mem hj))
    rw [prod_insert hi,sum_insert hi,sum_insert hi]
    have m := sum_nonneg (s := B) (f := w) (fun j hj => (p j (mem_insert_of_mem hj)).1)
    constructor
    · nlinarith
    · linarith only [y,mul_le_mul_of_nonneg_left x l]

/-- Moment projection, equation (14), the sharp bound on the product expression. -/
theorem fractional_variance_bound (B : Finset ι) (w : ι → ℝ)
    (p : ∀ i ∈ B, 0 ≤ w i ∧ w i ≤ 1) :
    min (B.sum w) 1 - 1 + ∏ i ∈ B, (1-w i) ≤
      1/2 * ∑ i ∈ B, w i*(1-w i) := by
  rcases le_total (B.sum w) 1 with h|h
  · rw [min_eq_left h]
    have e : (∑ i ∈ B, w i*(1-w i)) = B.sum w - ∑ i ∈ B, (w i)^2 := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    have m := sum_nonneg (s := B) (f := w) (fun j hj => (p j hj).1)
    linarith only [e,(pair_error B w p).2,mul_le_mul_of_nonneg_left h m]
  · rw [min_eq_right h]
    linarith only [variance_large B w p 0 le_rfl zero_le_one (by linarith)]

end Erdos708
