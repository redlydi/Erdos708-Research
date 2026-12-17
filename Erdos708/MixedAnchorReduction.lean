import Erdos708.Atoms
import Erdos708.FiniteCompensation

namespace Erdos708
open Finset
variable {ι : Type*} [DecidableEq ι]

theorem mixed_anchor_selection (S : Finset ℕ) (w : ℕ → ℝ) (s σ : ℝ)
    (primes : ∀ p ∈ S, p.Prime) (pos : ∀ p ∈ S, 0 ≤ w p) (sp : 0 ≤ s)
    (over : 2+2*σ < s+S.sum w) :
    ∃ D ⊆ S, (S.Nonempty → D.Nonempty) ∧
      (D.prod id)^2 ≤ S.prod id * max 1 (D.sup id) ∧ 1+σ < s+D.sum w := by
  obtain ⟨G,T,dis,un,g,t⟩ := atom_partition id S (fun i hi => (primes i hi).pos)
  have gs : G ⊆ S := un ▸ subset_union_left
  have ts : T ⊆ S := un ▸ subset_union_right
  have gn : 0 ≤ G.sum w := sum_nonneg fun p hp => pos p (gs hp)
  have tn : 0 ≤ T.sum w := sum_nonneg fun p hp => pos p (ts hp)
  have add : G.sum w+T.sum w = S.sum w := by rw [← sum_union dis,un]
  have square (B : Finset ℕ) (h : ∀ i ∈ B, (B.prod id)^2 ≤ S.prod id*i) :
      (B.prod id)^2 ≤ S.prod id * max 1 (B.sup id) := by
    by_cases ne : B.Nonempty
    · obtain ⟨i,hi⟩ := ne
      have le : i ≤ B.sup id := Finset.le_sup (f := id) hi
      exact (h i hi).trans (Nat.mul_le_mul_left _ (le.trans (le_max_right _ _)))
    · have e := Finset.not_nonempty_iff_eq_empty.mp ne
      subst B
      have pp : 1 ≤ S.prod id := Nat.pos_of_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun i hi => (primes i hi).pos.ne')
      simpa using pp
  by_cases eG : G.Nonempty
  · by_cases eT : T.Nonempty
    · by_cases a : 1+σ < s+G.sum w
      · exact ⟨G,gs,fun _ => eG,square G g,a⟩
      · exact ⟨T,ts,fun _ => eT,square T t,by linarith⟩
    · have e := Finset.not_nonempty_iff_eq_empty.mp eT
      have z : T.sum w = 0 := by simp [e]
      exact ⟨G,gs,fun _ => eG,square G g,by linarith⟩
  · have e := Finset.not_nonempty_iff_eq_empty.mp eG
    have z : G.sum w = 0 := by simp [e]
    have h : S.Nonempty → T.Nonempty := by
      intro sn
      simpa [← un,e] using sn
    exact ⟨T,ts,h,square T t,by linarith⟩

theorem mixed_rank_removal_margin (δ X Y : ℝ) (dp : 0 < δ) (du : δ ≤ 1)
    (over : 2+δ < X) (remain : (1-δ/32)*X-δ/32 ≤ Y) :
    2+δ/2 < Y := by
  have a := mul_pos (show 0 < 1-δ/32 by linarith) (show 0 < X-(2+δ) by linarith)
  have b := mul_nonneg dp.le (sub_nonneg.mpr du)
  nlinarith only [a,b,remain,dp]

theorem mixed_rank_from_price_cap (S : Finset ι) (w : ι → ℝ) (t δ : ℝ)
    (tp : 0 < t) (cap : ∀ i ∈ S, w i ≤ t) (over : δ < S.sum w) :
    δ/t < (S.card:ℝ) := by
  have a : S.sum w ≤ (S.card:ℝ)*t := by
    calc
      _ ≤ ∑ _i ∈ S, t := sum_le_sum cap
      _ = _ := by simp [nsmul_eq_mul]
  exact (div_lt_iff₀ tp).mpr (over.trans_le a)

theorem mixed_compensation_bad_rows (A : Finset ι) (B T : ι → ℝ) (δ : ℝ)
    (dp : 0 ≤ δ) (bp : ∀ i ∈ A, 0 ≤ B i) :
    (∑ i ∈ A, (T i-max (2-B i) 0)) ≤ δ*A.card +
      ∑ i ∈ A.filter (fun i => 2+δ < B i+T i ∧ δ < T i), (B i+T i) := by
  classical
  rw [sum_filter]
  have h : ∀ i ∈ A, T i-max (2-B i) 0 ≤
      δ+(if 2+δ < B i+T i ∧ δ < T i then B i+T i else 0) := by
    intro i hi
    by_cases bad : 2+δ < B i+T i ∧ δ < T i
    · rw [if_pos bad]
      linarith [bp i hi,le_max_right (2-B i) (0:ℝ)]
    · rw [if_neg bad,add_zero]
      by_contra! gt
      have a : δ < T i := by linarith [le_max_right (2-B i) (0:ℝ)]
      have b : 2+δ < B i+T i := by linarith [le_max_left (2-B i) (0:ℝ)]
      exact bad ⟨b,a⟩
  calc
    _ ≤ ∑ i ∈ A, (δ+(if 2+δ < B i+T i ∧ δ < T i then B i+T i else 0)) := sum_le_sum h
    _ = _ := by rw [sum_add_distrib]; simp [nsmul_eq_mul,mul_comm]

theorem mixed_positive_synthesis (n D R Δ ε₁ ε₂ c base residual full : ℝ)
    (np : 0 ≤ n) (rp : 0 ≤ R) (cp : 0 ≤ c) (dp : 0 ≤ Δ)
    (e1 : 0 ≤ ε₁) (e2 : 0 ≤ ε₂)
    (base_bound : base ≤ 2*n-D-c*R+ε₁)
    (split : full=base+residual-Δ) (comp : 0 ≤ full → residual ≤ D+ε₂) :
    full ≤ 2*n+ε₁+ε₂ ∧ (0 ≤ full → full ≤ 2*n-c*R-Δ+ε₁+ε₂) := by
  have cr := mul_nonneg cp rp
  constructor
  · by_cases h : 0 ≤ full
    · linarith [comp h]
    · linarith
  · intro h
    linarith [comp h]

end Erdos708
