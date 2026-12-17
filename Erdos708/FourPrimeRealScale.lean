import Erdos708.FourPrimeScale
import Mathlib.Data.Real.Archimedean

namespace Erdos708
open Finset

/-- Theorem C for arbitrary real scale and fixed real ratio. The prime
alphabet is recovered from the interval, with no distinctness needed. -/
theorem tau_le_four_prime_real_scale (C : ℝ) (hc : 1 < C) :
    ∃ X₀ : ℝ, ∀ (X : ℝ) (A : Finset ℕ) (M s : ℕ),
      X₀ ≤ X → M ∈ A → (∀ a ∈ A, a ≤ M) →
      (∀ a ∈ A, ∃ p q r t : ℕ, a = (p*q)*(r*t) ∧
        ∀ z ∈ ({p,q,r,t} : Finset ℕ), z.Prime ∧ X ≤ z ∧ (z:ℝ) ≤ C*X) →
      tau A (window s M) ≤ 2*A.card-1 := by
  obtain ⟨R,hr⟩ := exists_nat_ge (2*C)
  have rp : 1 ≤ R := by exact_mod_cast (show (1:ℝ) ≤ R by linarith)
  obtain ⟨N,hN⟩ := tau_le_four_prime_same_scale R rp
  refine ⟨max 1 (N:ℝ),?_⟩
  intro X A M s hx hm upper factors
  have one : 1 ≤ X := (le_max_left _ _).trans hx
  have nn : 0 ≤ X := by linarith
  let Y := ⌊X⌋₊
  have ny : N ≤ Y := (Nat.le_floor_iff nn).mpr ((le_max_right _ _).trans hx)
  have yp : 1 ≤ Y := (Nat.le_floor_iff nn).mpr (by simpa using one)
  have xy : X ≤ 2*(Y:ℝ) := by
    have h : X < (Y:ℝ) + 1 := Nat.lt_floor_add_one X
    linarith only [h,show (1:ℝ) ≤ Y by exact_mod_cast yp]
  have cx : C*X ≤ ((R*Y:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    have u := mul_le_mul_of_nonneg_left xy (show 0 ≤ C by linarith)
    have v := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg Y)
    linarith only [u,v]
  let P := (Icc Y (R*Y)).filter Nat.Prime
  apply hN A P Y M s ny hm upper
  · intro p hp
    exact ⟨(mem_filter.mp hp).2,mem_Icc.mp (mem_filter.mp hp).1⟩
  · intro a ha
    obtain ⟨p,q,r,t,e,h⟩ := factors a ha
    have mem (z : ℕ) (hz : z ∈ ({p,q,r,t} : Finset ℕ)) : z ∈ P := by
      obtain ⟨pr,lo,hi⟩ := h z hz
      have low : (Y:ℝ) ≤ z := (Nat.floor_le nn).trans lo
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by exact_mod_cast low,by exact_mod_cast hi.trans cx⟩,pr⟩
    exact ⟨p,mem p (by simp),q,mem q (by simp),r,mem r (by simp),t,mem t (by simp),e⟩

end Erdos708
