import Erdos708.Interpolation
import Erdos708.Deletion

namespace Erdos708
open Finset

/-- Boolean inversion on the coefficients of a finite certificate. -/
theorem certificate_inversion (a : Finset ℕ → ℝ) (D : Finset ℕ) :
    maskDelta (booleanValue a) D = a D := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    have h := mask_interpolation (booleanValue a) D
    unfold booleanValue at h
    rw [← add_sum_erase _ _ (mem_powerset_self D),
        ← add_sum_erase D.powerset a (mem_powerset_self D)] at h
    have eq : ∑ E ∈ D.powerset.erase D, maskDelta (booleanValue a) E =
        ∑ E ∈ D.powerset.erase D, a E :=
      sum_congr rfl fun E he => ih E (Finset.ssubset_iff_subset_ne.mpr
        ⟨mem_powerset.mp (mem_erase.mp he).2,(mem_erase.mp he).1⟩)
    exact add_right_cancel (h.trans (congrArg (a D + ·) eq.symm))

private theorem subset_cost (D : Finset ℕ) :
    (∑ E ∈ D.powerset, ((E.card:ℝ)+1)) ≤ 3^D.card := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert p D hp ih =>
    rw [sum_powerset_insert hp,card_insert_of_not_mem hp,pow_succ]
    have h : (∑ E ∈ D.powerset, (((insert p E).card:ℝ)+1)) =
        (∑ E ∈ D.powerset, ((E.card:ℝ)+1)) + ↑D.powerset.card := by
      rw [show (D.powerset.card:ℝ) = ∑ _ ∈ D.powerset, (1:ℝ) by simp,← sum_add_distrib]
      refine sum_congr rfl fun E he => ?_
      rw [card_insert_of_not_mem (fun h => hp (mem_powerset.mp he h)),Nat.cast_add,Nat.cast_one]
    rw [h,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 3) D.card]

/-- Feasible-monomial report, Proposition 1. On a feasible face the
certificate sandwich implies these bounds on every subface. -/
theorem automatic_certificate_norm (a : Finset ℕ → ℝ) (D : Finset ℕ)
    (w : ℕ → ℝ) (s : ℝ) (core : s < 1) (price : ∀ i ∈ D, w i ≤ 1)
    (sandwich : ∀ E ⊆ D, max (s + E.sum w - 2) 0 ≤ booleanValue a E ∧
      booleanValue a E ≤ max (s + E.sum w - 1) 0) :
    |a D| ≤ 3^D.card := by
  rw [← certificate_inversion a D]
  unfold maskDelta
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (subset_cost D))
  intro E he
  have sub := mem_powerset.mp he
  obtain ⟨l,u⟩ := sandwich E sub
  have b : E.sum w ≤ E.card := by
    simpa using sum_le_sum (s := E) (fun i h => price i (sub h))
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg ((le_max_right _ _).trans l)]
  exact u.trans (max_le (by linarith) (by positivity))

/-- High-moment report, Theorem 1. All low feasible coefficients vanish. -/
theorem low_face_vanishing (a : Finset ℕ → ℝ) (D : Finset ℕ) (w : ℕ → ℝ) (s : ℝ)
    (positive : ∀ i ∈ D, 0 ≤ w i) (low : s + D.sum w ≤ 1)
    (sandwich : ∀ E ⊆ D, 0 ≤ booleanValue a E ∧
      booleanValue a E ≤ max (s + E.sum w - 1) 0) : a D = 0 := by
  rw [← certificate_inversion a D]
  apply sum_eq_zero
  intro E he
  have sub := mem_powerset.mp he
  obtain ⟨l,u⟩ := sandwich E sub
  have b := sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => positive i hi)
  have z := le_antisymm (u.trans (max_le (by linarith) le_rfl)) l
  rw [z,mul_zero]


/-- Exact-budget report §2, coefficient estimate before the boundary tax. -/
theorem cheap_mask_bound (g : Finset ℕ → ℝ) (D : Finset ℕ) (c : ℝ) (pc : 0 ≤ c)
    (bound : ∀ A ⊆ D, |g A| ≤ ((A.card:ℝ)+1)*c) :
    |maskDelta g D| ≤ 3^D.card*c := by
  unfold maskDelta
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (subset_cost D) pc))
  rw [sum_mul]
  apply sum_le_sum
  intro E h
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact bound E (mem_powerset.mp h)

end Erdos708
