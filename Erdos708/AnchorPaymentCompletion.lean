import Erdos708.AnchorFamilies
import Erdos708.GlobalGluing

namespace Erdos708
open Finset
noncomputable section

theorem anchor_weighted_hypergraph_capacity {ι : Type*}
    (F : Finset ι) (P : Finset ℕ) (D : ι → Finset ℕ)
    (l : ι → ℝ) (w : ℕ → ℝ)
    (lp : ∀ e ∈ F, 0 ≤ l e)
    (nonempty : ∀ e ∈ F, (D e).Nonempty)
    (sub : ∀ e ∈ F, D e ⊆ P)
    (cap : ∀ p ∈ P, (∑ e ∈ F, if p ∈ D e then l e else 0) ≤ w p) :
    F.sum l ≤ P.sum w := by
  classical
  calc
    F.sum l ≤ ∑ e ∈ F, ∑ p ∈ P, if p ∈ D e then l e else 0 := by
      apply sum_le_sum
      intro e he
      obtain ⟨p,hp⟩ := nonempty e he
      have b := single_le_sum (s := P)
        (f := fun p => if p ∈ D e then l e else 0)
        (fun j _ => by
          change 0 ≤ if j ∈ D e then l e else 0
          by_cases t : j ∈ D e <;> simp [t,lp e he]) (sub e he hp)
      simpa only [if_pos hp] using b
    _ = ∑ p ∈ P, ∑ e ∈ F, if p ∈ D e then l e else 0 := sum_comm
    _ ≤ P.sum w := sum_le_sum cap

theorem anchor_weighted_hypergraph_penalty {ι β : Type*} [DecidableEq β]
    (F : Finset ι) (I : Finset β) (D : ι → Finset ℕ) (C : ι → Finset β)
    (P : β → Finset ℕ) (l : ι → ℝ) (w : ℕ → ℝ) (X : β → ℝ) (σ : ℝ)
    (sp : 0 < σ) (lp : ∀ e ∈ F, 0 ≤ l e)
    (nonempty : ∀ e ∈ F, (D e).Nonempty)
    (inside : ∀ e ∈ F, C e ⊆ I)
    (sub : ∀ e ∈ F, ∀ b ∈ C e, D e ⊆ P b)
    (load : ∀ b ∈ I, (P b).sum w ≤ X b)
    (heavy : ∀ e ∈ F, ∀ b ∈ C e, 1+σ ≤ X b)
    (cap : ∀ b ∈ I, ∀ p ∈ P b,
      (∑ e ∈ F, if p ∈ D e then l e else 0) ≤ w p) :
    (σ/(1+σ))*(∑ e ∈ F, l e*((C e).card:ℝ)) ≤
      ∑ b ∈ I, max (X b-1) 0 := by
  classical
  have cpos : 0 < 1+σ := by linarith
  have point (b : β) (hb : b ∈ I) :
      (σ/(1+σ))*(∑ e ∈ F, if b ∈ C e then l e else 0) ≤ max (X b-1) 0 := by
    let G := F.filter (fun e => b ∈ C e)
    rw [← sum_filter]
    change (σ/(1+σ))*G.sum l ≤ _
    by_cases ge : G.Nonempty
    · have bnd : G.sum l ≤ X b := by
        apply le_trans (anchor_weighted_hypergraph_capacity G (P b) D l w
          (fun e he => lp e (mem_filter.mp he).1)
          (fun e he => nonempty e (mem_filter.mp he).1)
          (fun e he => sub e (mem_filter.mp he).1 b (mem_filter.mp he).2) ?_) (load b hb)
        intro p hp
        refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_).trans (cap b hb p hp)
        intro e he _
        split_ifs <;> first | exact lp e he | exact le_rfl
      obtain ⟨e,he⟩ := ge
      have hx := heavy e (mem_filter.mp he).1 b (mem_filter.mp he).2
      have sc : (σ/(1+σ))*X b ≤ X b-1 := by
        rw [div_mul_eq_mul_div,div_le_iff₀ cpos]
        nlinarith only [hx]
      exact ((mul_le_mul_of_nonneg_left bnd (div_nonneg sp.le cpos.le)).trans sc).trans (le_max_left _ _)
    · have eq : G = ∅ := by
        by_contra h
        exact ge (nonempty_iff_ne_empty.mpr h)
      simp [eq,le_max_right]
  have total := sum_le_sum point
  rw [← mul_sum,sum_comm] at total
  have eq (e : ι) (he : e ∈ F) :
      (∑ b ∈ I, if b ∈ C e then l e else 0) = l e*((C e).card:ℝ) := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (inside e he)]
    simp [mul_comm]
  rw [sum_congr rfl eq] at total
  exact total

theorem anchor_convex_payment (Δ S W lam ε : ℝ)
    (lp : 0 ≤ lam) (lu : lam ≤ 1)
    (base : S-ε ≤ Δ) (extra : W ≤ lam*Δ) :
    S+W-((1-lam)*ε+lam*S) ≤ Δ := by
  have h := mul_le_mul_of_nonneg_left base (sub_nonneg.mpr lu)
  nlinarith only [h,extra]

theorem anchor_residual_row_bound (B T : ℝ) (tp : 0 ≤ T) :
    T-max (2-B) 0 ≤ min T (max (B-1) 0)+max (T-1) 0 := by
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem rank_three_arithmetic_rank (P : Finset ℕ) (M b : ℕ)
    (bp : 0 < b) (bM : b ≤ M)
    (prime : ∀ p ∈ P, p.Prime) (div : ∀ p ∈ P, p ∣ b)
    (large : ∀ p ∈ P, M < p^4) :
    P.card ≤ 3 := by
  classical
  by_contra! h
  have pn : P.Nonempty := card_pos.mp (by omega)
  let t := P.min' pn
  have ht : t ∈ P := min'_mem _ _
  have tp : 1 ≤ t := (prime t ht).pos
  have lower : t^P.card ≤ P.prod id := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => min'_le _ _ hp)
  have p4 : t^4 ≤ t^P.card := pow_le_pow_right₀ tp (by omega)
  have dv : P.prod id ∣ b := prod_primes_dvd b (s := P)
    (fun p hp => (prime p hp).prime) div
  have upper : P.prod id ≤ M := (Nat.le_of_dvd bp dv).trans bM
  exact (not_le_of_gt (large t ht)) (p4.trans (lower.trans upper))

end
end Erdos708
