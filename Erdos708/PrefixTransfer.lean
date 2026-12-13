import Erdos708.ArithmeticMoments

namespace Erdos708
open Finset

private theorem layer_step (S : Finset ℕ) (X : ℕ → ℝ) (t u : ℝ) (tu : t ≤ u)
    (gap : ∀ a ∈ S, t < X a → u ≤ X a) :
    ∑ a ∈ S, max (X a-t) 0 =
    (∑ a ∈ S, max (X a-u) 0) + ((S.filter fun a => t < X a).card:ℝ)*(u-t) := by
  rw [← nsmul_eq_mul,← sum_const,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i h
  by_cases g : t < X i
  · rw [if_pos g,max_eq_left (by linarith),max_eq_left (by linarith [gap i h g])]
    ring
  · rw [if_neg g,max_eq_right (by linarith),max_eq_right (by linarith),add_zero]

private theorem layer_compare (G I : Finset ℕ) (X Y : ℕ → ℝ) (c : ℝ)
    (count : ∀ t : ℝ, 0 ≤ t → ((G.filter fun a => t < X a).card:ℝ) ≤
      c * (I.filter fun b => t < Y b).card)
    (K : Finset ℝ) (t : ℝ) (tp : 0 ≤ t)
    (g : ∀ a ∈ G, t < X a → X a ∈ K) (i : ∀ b ∈ I, t < Y b → Y b ∈ K) :
    ∑ a ∈ G, max (X a-t) 0 ≤ c * ∑ b ∈ I, max (Y b-t) 0 := by
  induction K using Finset.induction_on_min generalizing t with
  | h0 =>
    have z : ∀ a ∈ G, max (X a-t) 0 = 0 := fun a ha =>
      max_eq_right (sub_nonpos.mpr (le_of_not_gt fun h => not_mem_empty _ (g a ha h)))
    have w : ∀ b ∈ I, max (Y b-t) 0 = 0 := fun b hb =>
      max_eq_right (sub_nonpos.mpr (le_of_not_gt fun h => not_mem_empty _ (i b hb h)))
    rw [sum_eq_zero z,sum_eq_zero w,mul_zero]
  | @step u K first ih =>
    have next (v x : ℝ) (h : t ≤ v) (a : u ≤ v) (l : v < x)
        (m : t < x → x ∈ insert u K) : x ∈ K :=
      (mem_insert.mp (m (h.trans_lt l))).resolve_left (ne_of_gt (a.trans_lt l))
    rcases le_total u t with h|h
    · exact ih t tp (fun a ha l => next t _ le_rfl h l (g a ha))
        (fun b hb l => next t _ le_rfl h l (i b hb))
    have step := ih u (tp.trans h) (fun a ha l => next u _ h le_rfl l (g a ha))
        (fun b hb l => next u _ h le_rfl l (i b hb))
    have lb (x : ℝ) (m : x ∈ insert u K) : u ≤ x :=
      (mem_insert.mp m).elim (fun e => e.ge) (fun r => (first _ r).le)
    rw [layer_step G X t u h (fun a ha l => lb _ (g a ha l)),
      layer_step I Y t u h (fun b hb l => lb _ (i b hb l)),mul_add,← mul_assoc]
    exact add_le_add step (mul_le_mul_of_nonneg_right (count t tp) (sub_nonneg.mpr h))

/-- Exact-prefix report §3. The finite implication uses the disjoint banks
and relative count estimates at each threshold, before the asymptotic step. -/
theorem prefix_bank_transfer {ι : Type*} (G I : Finset ℕ) (X : ℕ → ℝ)
    (η c : ℝ) (ep : 0 ≤ η) (cp : 0 ≤ c)
    (banks : ∀ t : ℝ, 0 ≤ t → ∃ (F : Finset ι) (J K : ι → Finset ℕ),
      G.filter (fun a => t < X a - 2 - η) ⊆ F.biUnion J ∧
      (F : Set ι).PairwiseDisjoint K ∧
      F.biUnion K ⊆ I.filter (fun b => t < X b - 1) ∧
      ∀ j ∈ F, ((J j).card:ℝ) ≤ c * (K j).card) :
    ∑ a ∈ G, max (X a-2) 0 ≤ c * (∑ b ∈ I, max (X b-1) 0) + G.card*η := by
  let Y := fun a => X a-2-η
  let Z := fun b => X b-1
  have cnt (t : ℝ) (tp : 0 ≤ t) : ((G.filter fun a => t < Y a).card:ℝ) ≤
      c * (I.filter fun b => t < Z b).card := by
    obtain ⟨F,J,K,src,dis,tgt,h⟩ := banks t tp
    refine (Nat.cast_le.mpr ((card_le_card src).trans card_biUnion_le)).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum h).trans ?_
    rw [← mul_sum,← Nat.cast_sum,← card_biUnion dis]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card tgt)) cp
  have e := layer_compare G I Y Z c cnt (G.image Y ∪ I.image Z) 0 le_rfl
    (fun a h _ => mem_union_left _ (mem_image_of_mem _ h))
    (fun b h _ => mem_union_right _ (mem_image_of_mem _ h))
  simp only [sub_zero] at e
  refine le_trans ?_ (add_le_add_right e (G.card*η))
  rw [← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  apply sum_le_sum
  intro a _
  unfold Y
  exact max_le (by linarith [le_max_left (X a-2-η) 0])
    (add_nonneg (le_max_right _ _) ep)

end Erdos708
