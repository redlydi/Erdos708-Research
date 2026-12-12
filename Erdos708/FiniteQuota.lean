import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Erdos708
open Finset

private theorem quota_cut {ι : Type*} (I : Finset ι) (z b : ι → ℝ)
    (hb : ∀ i ∈ I, 0 ≤ b i) (m : ℝ) (hm : 0 ≤ m) :
    ∃ l : ℝ, 0 ≤ l ∧ (∑ i ∈ I.filter (fun i => l*b i < z i), b i) ≤ m ∧
      (l = 0 ∨ m ≤ ∑ i ∈ I.filter (fun i => l*b i ≤ z i), b i) := by
  classical
  let R := (I.filter (fun i => 0 < b i)).image (fun i => z i / b i)
  let U := fun r : ℝ => ∑ i ∈ I.filter (fun i => r*b i ≤ z i), b i
  let F := insert 0 (R.filter (fun r => 0 < r ∧ m ≤ U r))
  have ne : F.Nonempty := ⟨0,mem_insert_self _ _⟩
  let l := F.max' ne
  have hl : l ∈ F := max'_mem _ _
  have lp : 0 ≤ l := le_max' _ _ (mem_insert_self _ _)
  refine ⟨l,lp,?_,?_⟩
  · let G := R.filter (fun r => l < r)
    by_cases ng : G.Nonempty
    · let u := G.min' ng
      have gu : u ∈ G := min'_mem _ _
      obtain ⟨ur,lu⟩ := mem_filter.mp gu
      have um : U u < m := by
        by_contra! h
        have uf : u ∈ F := mem_insert_of_mem (mem_filter.mpr ⟨ur,lp.trans_lt lu,h⟩)
        exact (not_le_of_gt lu) (le_max' _ _ uf)
      refine le_trans ?_ um.le
      dsimp [U]
      rw [sum_filter,sum_filter]
      apply sum_le_sum
      intro i hi
      split_ifs with h e
      · exact le_rfl
      · by_contra! bi
        have ig : z i / b i ∈ G :=
          mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mpr ⟨hi,bi⟩),(lt_div_iff₀ bi).mpr h⟩
        exact e ((le_div_iff₀ bi).mp (min'_le _ _ ig))
      · exact hb i hi
      · exact le_rfl
    · refine le_trans (le_of_eq (sum_eq_zero ?_)) hm
      intro i hi
      obtain ⟨ii,h⟩ := mem_filter.mp hi
      by_contra neq
      have bi := lt_of_le_of_ne (hb i ii) (Ne.symm neq)
      exact ng ⟨z i / b i,mem_filter.mpr
        ⟨mem_image_of_mem _ (mem_filter.mpr ⟨ii,bi⟩),(lt_div_iff₀ bi).mpr h⟩⟩
  · rcases mem_insert.mp hl with a|a
    · exact Or.inl a
    · exact Or.inr (mem_filter.mp a).2.2

/-- Exact shared-price quota duality in (9), including zero weights,
ties, a zero budget and an inactive constraint. Both optima are attained. -/
theorem finite_quota_duality {ι : Type*} (I : Finset ι) (z b : ι → ℝ)
    (hb : ∀ i ∈ I, 0 ≤ b i) (m : ℝ) (hm : 0 ≤ m) :
    let feasible := fun w : ι → ℝ => (∀ i ∈ I, 0 ≤ w i ∧ w i ≤ 1) ∧
      (∑ i ∈ I, b i*w i) ≤ m
    let primal := fun w : ι → ℝ => ∑ i ∈ I, z i*w i
    let dual := fun l : ℝ => l*m + ∑ i ∈ I, max (z i-l*b i) 0
    ∃ w l, feasible w ∧ 0 ≤ l ∧ primal w = dual l ∧
      (∀ v, feasible v → primal v ≤ primal w) ∧ (∀ r, 0 ≤ r → dual l ≤ dual r) := by
  classical
  intro feasible primal dual
  have weak (v : ι → ℝ) (hv : feasible v) (r : ℝ) (hr : 0 ≤ r) : primal v ≤ dual r := by
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left hv.2 hr)
      (∑ i ∈ I, max (z i-r*b i) 0))
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have a := hv.1 i hi
    rcases le_total (z i-r*b i) 0 with h|h
    · rw [max_eq_right h]
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg h a.1]
    · rw [max_eq_left h]
      nlinarith only [mul_le_mul_of_nonneg_left a.2 h]
  obtain ⟨l,lp,lo,high⟩ := quota_cut I z b hb m hm
  let A := ∑ i ∈ I.filter (fun i => l*b i < z i), b i
  let B := ∑ i ∈ I.filter (fun i => l*b i ≤ z i), b i
  have mix : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1-t)*A+t*B ≤ m ∧ l*((1-t)*A+t*B) = l*m := by
    change A ≤ m at lo
    rcases high with h|h
    · exact ⟨0,le_rfl,zero_le_one,by simpa using lo,by simp [h]⟩
    · change m ≤ B at h
      by_cases e : A = m
      · exact ⟨0,le_rfl,zero_le_one,by simp [e],by simp [e]⟩
      have p : 0 < B-A := sub_pos.mpr ((lt_of_le_of_ne lo e).trans_le h)
      have eq : (1-(m-A)/(B-A))*A+(m-A)/(B-A)*B = m := by field_simp; ring
      exact ⟨_,div_nonneg (sub_nonneg.mpr lo) p.le,(div_le_one p).mpr (by linarith),
        eq.le,congrArg (l*·) eq⟩
  obtain ⟨t,t0,t1,cost,slack⟩ := mix
  let w := fun i => (1-t)*(if l*b i < z i then (1:ℝ) else 0) +
    t*(if l*b i ≤ z i then 1 else 0)
  have simple (i : ι) : 0 ≤ w i ∧ w i ≤ 1 ∧ (z i-l*b i)*w i = max (z i-l*b i) 0 := by
    dsimp [w]
    rcases lt_trichotomy (l*b i) (z i) with h|h|h
    · rw [if_pos h,if_pos h.le,max_eq_left (sub_nonneg.mpr h.le)]
      simp
    · simp [h,t0,t1]
    · simp [not_lt.mpr h.le,not_le.mpr h,max_eq_right (sub_nonpos.mpr h.le)]
  have weight : (∑ i ∈ I, b i*w i) = (1-t)*A+t*B := by
    dsimp [A,B]
    rw [sum_filter,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [w]
    split_ifs <;> ring
  have ok : feasible w := ⟨fun i _ => ⟨(simple i).1,(simple i).2.1⟩,weight.le.trans cost⟩
  have eq : primal w = dual l := by
    dsimp [dual,primal]
    rw [← slack,← weight,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← (simple i).2.2]
    ring
  exact ⟨w,l,ok,lp,eq,fun v hv => (weak v hv l lp).trans_eq eq.symm,
    fun r hr => eq.symm.le.trans (weak w ok r hr)⟩

end Erdos708
