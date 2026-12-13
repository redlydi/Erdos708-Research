import Erdos708.FiniteCompensation
import Erdos708.DiscountedLP
import Erdos708.Deficit

namespace Erdos708
open Finset

variable {ι : Type*} [DecidableEq ι]

theorem mixed_triple_pointwise (B : Finset ι) (T : Finset (Finset ι))
    (w : ι → ℝ) (X : ℝ)
    (pos : ∀ i ∈ B, 0 ≤ w i) (load : B.sum w ≤ X)
    (triple : ∀ E ∈ T, E.card = 3 ∧ E ⊆ B) :
    (4-(B.card:ℝ))*(∑ E ∈ T, max (E.sum w-1) 0) ≤ max (X-1) 0 := by
  have nn : 0 ≤ ∑ E ∈ T, max (E.sum w-1) 0 :=
    sum_nonneg fun _ _ => le_max_right _ _
  by_cases big : 4 ≤ B.card
  · have a : (4:ℝ) ≤ B.card := by exact_mod_cast big
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a) nn).trans (le_max_right _ _)
  by_cases small : B.card < 3
  · have empty : T = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨E,he⟩
      have h := card_le_card (triple E he).2
      rw [(triple E he).1] at h
      omega
    simp [empty,le_max_right]
  · have bc : B.card = 3 := by omega
    have sub : T ⊆ {B} := by
      intro E he
      have same : E = B := eq_of_subset_of_card_le (triple E he).2 (by rw [bc,(triple E he).1])
      simp [same]
    have h := sum_le_sum_of_subset_of_nonneg (f := fun E => max (E.sum w-1) 0) sub
      (fun _ _ _ => le_max_right _ _)
    rw [sum_singleton] at h
    rw [bc]
    norm_num only [Nat.cast_ofNat,show (4:ℝ)-3=1 by norm_num,one_mul]
    exact h.trans (max_le_max (show B.sum w-1 ≤ X-1 by linarith only [load]) le_rfl)

theorem dense_two_band_profile (i j : ℕ)
    (cost : 144*i+269*j ≤ 1000) (over : 2000 < 300*i+550*j) :
    i=5 ∧ j=1 := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> omega

theorem dense_two_band_payment :
    (5:ℝ)*(3/10)+11/20-2 = 1/20 ∧
    (Nat.choose 5 2:ℝ)*(2*(3/10)+11/20-1) = 3/2 ∧
    (1/30:ℝ)*(3/2) = 1/20 := by
  norm_num [Nat.choose]

theorem rare_hinge_sum (B : Finset ι) (w : ι → ℝ) (c : ℝ)
    (cp : 0 ≤ c) (pos : ∀ i ∈ B, 0 ≤ w i) :
    (∑ i ∈ B, max (w i-c) 0) ≤ max (B.sum w-c) 0 := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert i B hi ih =>
    have p := pos i (mem_insert_self ..)
    have bp := fun j hj => pos j (mem_insert_of_mem hj)
    have n := sum_nonneg bp
    rw [sum_insert hi,sum_insert hi]
    refine (add_le_add_left (ih bp) _).trans ?_
    simp only [max_def]
    split_ifs <;> linarith

theorem rare_increment_payment (B : Finset ι) (w : ι → ℝ) (s u v : ℝ)
    (sp : 0 ≤ s) (su : s ≤ 1) (us : s ≤ u)
    (pos : ∀ i ∈ B, 0 ≤ w i) (vl : B.sum w ≤ v) :
    (∑ i ∈ B, max (w i-(1-s)) 0) ≤ max (u+v-1) 0-max (u-1) 0 := by
  refine (rare_hinge_sum B w (1-s) (by linarith) pos).trans ?_
  have vp : 0 ≤ v := (sum_nonneg pos).trans vl
  simp only [max_def]
  split_ifs <;> linarith

theorem rare_three_resource_identity (B : Finset ι) (Y Y₀ s : ι → ℝ)
    (mono : ∀ b ∈ B, Y₀ b ≤ Y b) :
    (∑ b ∈ B, max (Y b-1) 0) =
      (∑ b ∈ B, (max (Y b-1) 0-max (Y₀ b-1) 0)) +
      (∑ b ∈ B.filter (fun b => 1 ≤ s b), max (Y₀ b-1) 0) +
      (∑ b ∈ B.filter (fun b => s b < 1), max (Y₀ b-1) 0) ∧
    0 ≤ ∑ b ∈ B, (max (Y b-1) 0-max (Y₀ b-1) 0) := by
  constructor
  · rw [sum_sub_distrib,sum_filter,sum_filter]
    have e : (∑ b ∈ B, (if 1 ≤ s b then max (Y₀ b-1) 0 else 0)) +
        (∑ b ∈ B, (if s b < 1 then max (Y₀ b-1) 0 else 0)) =
        ∑ b ∈ B, max (Y₀ b-1) 0 := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro b hb
      by_cases h : 1 ≤ s b <;> simp [h,not_lt.mpr,lt_of_not_ge]
    linarith only [e]
  · exact sum_nonneg fun b hb => sub_nonneg.mpr (max_le_max (by linarith [mono b hb]) le_rfl)

theorem triangle_cover_gap :
    (∃ a b c : ℕ, a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧
      1 ≤ a+b ∧ 1 ≤ b+c ∧ 1 ≤ c+a ∧ a+b+c=2) ∧
    (∀ a b c : ℕ, 1 ≤ a+b → 1 ≤ b+c → 1 ≤ c+a → 2 ≤ a+b+c) ∧
    (∃ a b c : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 ∧
      1 ≤ a+b ∧ 1 ≤ b+c ∧ 1 ≤ c+a ∧ a+b+c=3/2) ∧
    (∀ a b c : ℝ, 1 ≤ a+b → 1 ≤ b+c → 1 ≤ c+a → 3/2 ≤ a+b+c) := by
  refine ⟨⟨1,1,0,by decide⟩,?_,⟨1/2,1/2,1/2,by norm_num⟩,?_⟩
  · intro a b c h1 h2 h3
    omega
  · intro a b c h1 h2 h3
    linarith

theorem triangle_total_gap (T : ℕ) :
    ((2*T+1:ℕ):ℝ) - (3*(T:ℝ)/2+1) = ((3*T+1:ℕ):ℝ)/6-1/6 := by
  push_cast
  ring

end Erdos708
