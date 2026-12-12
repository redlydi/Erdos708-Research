import Erdos708.Problem
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat

namespace Erdos708
open Finset

def shiftPeriod (M : ℕ) := (Icc 1 M).lcm id

private theorem translate_cover {M s t : ℕ} {A B : Finset ℕ}
    (eqv : Nat.ModEq (shiftPeriod M) s t) (sub : B ⊆ window s M) (cov : Covers M A B) :
    ∃ C ⊆ window t M, Covers M A C ∧ C.card = B.card := by
  let f := fun b : ℕ => t + (b-s)
  have bounds (b : ℕ) (hb : b ∈ B) := mem_Ioc.mp (sub hb)
  have inj : Set.InjOn f (↑B) := by
    intro b hb c hc eq
    have := bounds b hb
    have := bounds c hc
    dsimp [f] at eq
    omega
  refine ⟨B.image f, ?_, ?_, card_image_of_injOn inj⟩
  · intro c hc
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
    have := bounds b hb
    apply mem_Ioc.mpr
    dsimp [f]
    omega
  · intro p hp j hj small
    let q := p^j
    have divides : q ∣ shiftPeriod M := dvd_lcm (f := id)
      (mem_Icc.mpr ⟨pow_pos hp.pos j, small⟩ : q ∈ Icc 1 M)
    have preserve (b : ℕ) (hb : b ∈ B) : q ∣ b ↔ q ∣ f b := by
      have := (eqv.add_right (b-s)).dvd_iff divides
      have orig : s + (b-s) = b := by have := bounds b hb; omega
      rwa [orig] at this
    apply (cov p hp j hj small).trans
    unfold countLevel
    rw [filter_image, card_image_of_injOn (inj.mono (filter_subset _ _))]
    exact card_le_card (fun b hb => mem_filter.mpr
      ⟨(mem_filter.mp hb).1,(preserve b (mem_filter.mp hb).1).mp (mem_filter.mp hb).2⟩)

/-- The minimum prime-power cover is periodic in the shift, including when
the new interval is arbitrarily far from the origin. -/
theorem H_periodic (M s t : ℕ) (A : Finset ℕ) (eqv : Nat.ModEq (shiftPeriod M) s t) :
    H M A (window s M) = H M A (window t M) := by
  apply congrArg sInf
  ext k
  constructor
  · rintro ⟨B, sub, cov, rfl⟩
    exact translate_cover eqv sub cov
  · rintro ⟨B, sub, cov, rfl⟩
    exact translate_cover eqv.symm sub cov

end Erdos708
