import Erdos708.ShortSieveCompletion
namespace Erdos708
open Finset
theorem capped_prime_pool_binomial_mainterm (P : Finset ℕ) (s M k : ℕ)
    (prime : ∀ p ∈ P, p.Prime) :
    |(∑ D ∈ P.powersetCard k, (countLevel (window s M) (D.prod id):ℝ))-
      (M:ℝ)*(∑ D ∈ P.powersetCard k, (1:ℝ)/(D.prod id:ℕ))| ≤
      ((P.powersetCard k).card:ℝ) := by
  rw [mul_sum, ← sum_sub_distrib]
  simp only [mul_one_div]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ D ∈ P.powersetCard k, (1:ℝ) := by
      refine sum_le_sum fun D hD => selberg_window_floor_error s M _ ?_
      exact prod_pos fun p hp => (prime p ((mem_powersetCard.mp hD).1 hp)).pos
    _ = _ := by simp

theorem capped_prime_pool_product_card_bound (P : Finset ℕ) (k : ℕ) (X : ℝ)
    (hX : 0 ≤ X) (prime : ∀ p ∈ P, p.Prime)
    (small : ∀ D ∈ P.powersetCard k, ((D.prod id:ℕ):ℝ) ≤ X) :
    ((P.powersetCard k).card:ℝ) ≤ X := by
  classical
  let S := P.powersetCard k
  have inj : Set.InjOn (fun D : Finset ℕ => D.prod id) (S : Set (Finset ℕ)) := by
    intro D hD E hE eq
    have d := (mem_powersetCard.mp (show D ∈ P.powersetCard k from hD)).1
    have e := (mem_powersetCard.mp (show E ∈ P.powersetCard k from hE)).1
    have inc (A B : Finset ℕ) (a : A ⊆ P) (b : B ⊆ P) (h : A.prod id = B.prod id) : A ⊆ B := by
      intro p hp
      have pp := prime p (a hp)
      have dv := dvd_prod_of_mem id hp
      rw [h] at dv
      obtain ⟨q,hq,pq⟩ := (pp.prime.dvd_finset_prod_iff id).mp dv
      have pe := (Nat.prime_dvd_prime_iff_eq pp (prime q (b hq))).mp pq
      exact pe ▸ hq
    exact Subset.antisymm (inc D E d e eq) (inc E D e d eq.symm)
  have incl : S.image (fun D => D.prod id) ⊆ Icc 1 ⌊X⌋₊ := by
    intro m hm
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hm
    exact mem_Icc.mpr
      ⟨prod_pos fun p hp => (prime p ((mem_powersetCard.mp hD).1 hp)).pos,
        Nat.le_floor (small D hD)⟩
  have h := card_le_card incl
  rw [card_image_of_injOn inj,Nat.card_Icc] at h
  have hn : S.card ≤ ⌊X⌋₊ := h.trans (by omega)
  exact (Nat.cast_le.mpr hn).trans (Nat.floor_le hX)
end Erdos708
