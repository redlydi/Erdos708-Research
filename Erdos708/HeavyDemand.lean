import Erdos708.Prices
import Mathlib.Tactic.Ring

namespace Erdos708
open Finset
open scoped Classical
noncomputable section

/-- Heavy optima §2. A second distinct heavy price keeps the target
penalty linear after lowering p alone to one half. -/
theorem heavy_demand (P A I : Finset ℕ) (v : ℕ → ℕ → ℝ) (w : ℕ → ℝ)
    (pos : ∀ b ∈ I, ∀ i ∈ P, 0 ≤ v b i) (wp : ∀ i ∈ P, 0 ≤ w i)
    (opt : ∀ u : ℕ → ℝ, (∀ i ∈ P, 0 ≤ u i ∧ u i ≤ w i) →
      objective A I (load P v u) ≤ objective A I (load P v w))
    (p : ℕ) (hp : p ∈ P) (heavy : 1/2 < w p)
    (T : Finset ℕ) (sub : T ⊆ I)
    (two : ∀ b ∈ T, 1 ≤ v b p ∧ ∃ q ∈ P, q ≠ p ∧ 1/2 < w q ∧ 1 ≤ v b q) :
    (T.card:ℝ) ≤ ∑ a ∈ A, v a p := by
  let u := fun i => if i = p then (1:ℝ)/2 else w i
  have h (i : ℕ) (g : i ∈ P) : 0 ≤ u i ∧ u i ≤ w i := by
    unfold u
    split
    · next e => subst i; exact ⟨by norm_num,heavy.le⟩
    · exact ⟨wp i g,le_rfl⟩
  let S := I.filter fun b => 1 ≤ load P v u b
  have ts : T ⊆ S := by
    intro b hb
    obtain ⟨a,q,hq,ne,c,d⟩ := two b hb
    refine mem_filter.mpr ⟨sub hb,?_⟩
    have pair : ({p,q} : Finset ℕ) ⊆ P := insert_subset hp (singleton_subset_iff.mpr hq)
    unfold load
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg pair
      (fun i hi _ => mul_nonneg (h i hi).1 (pos b (sub hb) i hi)))
    simp [u,ne,Ne.symm ne]
    nlinarith
  have m := lowering_prices P A I v w u (fun i g => (h i g).2) pos
  rw [sum_eq_single_of_mem p hp (by
    intro i _ ne
    simp [u,ne])] at m
  have y := m.trans (sub_nonpos.mpr (opt u h))
  have k : ∑ b ∈ S, v b p ≤ ∑ a ∈ A, v a p := by
    apply sub_nonpos.mp
    exact nonpos_of_mul_nonpos_right y (by simp [u]; linarith)
  have l : (T.card:ℝ) ≤ ∑ b ∈ T, v b p := by
    simpa using sum_le_sum (s := T) (fun b g => (two b g).1)
  exact l.trans ((sum_le_sum_of_subset_of_nonneg ts
    (fun b hb _ => pos b (mem_filter.mp hb).1 p hp)).trans k)

/-- Profile compensation (2), with a witness attaining the discounted minimum. -/
theorem residual_budget_saving (I : Finset ℕ) (C : Set (ℕ → ℝ)) (m : ℕ → ℝ)
    (K L : ℝ) (attained : ∃ x ∈ C, (∑ b ∈ I, (1-m b)*x b) = L)
    (minimum : ∀ x ∈ C, L ≤ ∑ b ∈ I, (1-m b)*x b) :
    IsGreatest ((fun x : ℕ → ℝ => (∑ b ∈ I, m b*x b) - (I.sum x-K)) '' C) (K-L) := by
  have e (x : ℕ → ℝ) :
      (∑ b ∈ I, m b*x b) - (I.sum x-K) = K-(∑ b ∈ I, (1-m b)*x b) := by
    simp only [sub_mul,one_mul,sum_sub_distrib]
    ring
  obtain ⟨x,hx,h⟩ := attained
  refine ⟨⟨x,hx,(e x).trans (by rw [h])⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  dsimp only
  rw [e]
  exact sub_le_sub_left (minimum y hy) K

end
end Erdos708
