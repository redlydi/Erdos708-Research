import Erdos708.HeavyDemand
import Erdos708.GlobalGluing
import Erdos708.FractionalVariance

namespace Erdos708
open Finset

theorem forest_hinge_increment (a b h : ℝ) (ab : a ≤ b) (hp : 0 ≤ h) :
    max (a+h-1) 0 - max (a-1) 0 ≤
      max (b+h-1) 0 - max (b-1) 0 := by
  simp only [max_def]
  split_ifs <;> linarith

theorem forest_mixed_difference (a h k : ℝ) (hp : 0 ≤ h) (kp : 0 ≤ k) :
    0 ≤ max (a+h+k-1) 0 - max (a+h-1) 0 -
      max (a+k-1) 0 + max (a-1) 0 := by
  have e := forest_hinge_increment a (a+h) k (by linarith) kp
  linarith

theorem forest_pair_interaction (a b : ℝ) (ap : 0 ≤ a) (bp : 0 ≤ b) :
    max (a+b-1) 0 - max (a-1) 0 - max (b-1) 0 =
      max (min 1 a + min 1 b - 1) 0 := by
  simp only [max_def,min_def]
  split_ifs <;> linarith

theorem forest_pointwise (J : Finset ℕ) (w : ℕ → ℝ)
    (parent : ℕ → Option ℕ) (wp : ∀ i ∈ J, 0 ≤ w i)
    (order : ∀ i ∈ J, ∀ p, parent i = some p → p ∈ J ∧ p < i) :
    (∑ i ∈ J, (match parent i with
      | none => max (w i-1) 0
      | some p => max (w p+w i-1) 0 - max (w p-1) 0)) ≤
      max (J.sum w-1) 0 := by
  induction J using Finset.induction_on_max with
  | h0 => simp
  | @step j J hj ih =>
    have nj : j ∉ J := fun h => lt_irrefl j (hj j h)
    have pos : ∀ i ∈ J, 0 ≤ w i := fun i hi => wp i (mem_insert_of_mem hi)
    have ord : ∀ i ∈ J, ∀ p, parent i = some p → p ∈ J ∧ p < i := by
      intro i hi p e
      obtain ⟨pm,lt⟩ := order i (mem_insert_of_mem hi) p e
      have ne : p ≠ j := by
        intro eq
        subst p
        exact (not_lt_of_ge (hj i hi).le) lt
      exact ⟨(mem_insert.mp pm).resolve_left ne,lt⟩
    have prev := ih pos ord
    have nn : 0 ≤ J.sum w := sum_nonneg pos
    have wj := wp j (mem_insert_self _ _)
    rw [sum_insert nj,sum_insert nj]
    cases e : parent j with
    | none =>
      simp only [e]
      have h := forest_hinge_increment 0 (J.sum w) (w j) nn wj
      have h' : max (w j-1) 0 ≤ max (J.sum w+w j-1) 0 - max (J.sum w-1) 0 := by
        simpa only [zero_add,show max ((0:ℝ)-1) 0 = 0 by norm_num,sub_zero] using h
      rw [add_comm (w j)]
      simpa only [sub_add_cancel] using add_le_add h' prev
    | some p =>
      simp only [e]
      obtain ⟨pm,lt⟩ := order j (mem_insert_self _ _) p e
      have hp : p ∈ J := (mem_insert.mp pm).resolve_left (ne_of_lt lt)
      have h := forest_hinge_increment (w p) (J.sum w) (w j)
        (single_le_sum pos hp) wj
      rw [add_comm (w j)]
      simpa only [sub_add_cancel] using add_le_add h prev

theorem forest_cycle_obstruction :
    max ((3:ℝ)-1) 0 <
      3*max ((1:ℝ)-1) 0 + 3*(max ((1:ℝ)+1-1) 0-2*max ((1:ℝ)-1) 0) := by
  norm_num

theorem exact_pair_jensen (a b : ℝ) (ap : 0 ≤ a) (au : a ≤ 1)
    (bp : 0 ≤ b) (bu : b ≤ 1) :
    let j := min (a*b) ((1-a)*(1-b))
    0 ≤ j ∧ j ≤ 1/4 ∧ j ≤ a*(1-a) ∧ j ≤ b*(1-b) ∧
      a*b-j = max (a+b-1) 0 := by
  dsimp only
  have an := mul_nonneg ap bp
  have bn := mul_nonneg (sub_nonneg.mpr au) (sub_nonneg.mpr bu)
  by_cases h : a+b ≤ 1
  · rw [min_eq_left (by nlinarith),max_eq_right (by linarith)]
    have ha := mul_le_mul_of_nonneg_left (show b ≤ 1-a by linarith) ap
    have hb := mul_le_mul_of_nonneg_left (show a ≤ 1-b by linarith) bp
    exact ⟨an,by nlinarith [sq_nonneg (a-1/2)],ha,by nlinarith [hb],by ring⟩
  · rw [min_eq_right (by nlinarith),max_eq_left (by linarith)]
    have ha := mul_le_mul_of_nonneg_right (show 1-b ≤ a by linarith) (sub_nonneg.mpr au)
    have hb := mul_le_mul_of_nonneg_right (show 1-a ≤ b by linarith) (sub_nonneg.mpr bu)
    exact ⟨bn,by nlinarith [sq_nonneg (a-1/2)],by nlinarith [ha],by nlinarith [hb],by ring⟩

theorem normalized_pair_variance (w d : ℝ) (wp : 0 ≤ w) (wu : w ≤ 1)
    (dp : 0 < d) (du : d ≤ 1) :
    let v := min (w/d) 1
    d*v*(1-v) ≤ w*(1-w) := by
  dsimp only
  by_cases h : w ≤ d
  · rw [min_eq_left ((div_le_iff₀ dp).2 (by simpa using h))]
    have hd : w ≤ w/d := (le_div_iff₀ dp).2 (by nlinarith [mul_nonneg wp (sub_nonneg.mpr du)])
    have eq : d*(w/d) = w := by field_simp
    rw [eq]
    exact mul_le_mul_of_nonneg_left (by linarith) wp
  · rw [min_eq_right ((le_div_iff₀ dp).2 (by linarith))]
    simpa using mul_nonneg wp (sub_nonneg.mpr wu)

theorem two_group_source_hinge (a b d : ℝ) (du : d ≤ 1) :
    max (a+b-d-1) 0 ≤
      max (a-max d (1+d-b)) 0 + max (b-max d (1+d-a)) 0 := by
  simp only [max_def]
  split_ifs <;> linarith

theorem heavy_mass_numeric_threshold :
    (3/2:ℝ)-(3/2)^2/2+(3/2)^3/6-(3/2)^4/24 = 93/128 ∧
    (1:ℝ)/3+Real.sqrt (4/27) < 93/128 := by
  constructor
  · norm_num
  · have hn : (0:ℝ) ≤ Real.sqrt (4/27) := Real.sqrt_nonneg _
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 4/27 by norm_num)
    by_contra h
    push_neg at h
    have t : (93/128:ℝ)-1/3 ≤ Real.sqrt (4/27) := by linarith
    have z := mul_nonneg (sub_nonneg.mpr t)
      (show 0 ≤ Real.sqrt (4/27) + ((93/128:ℝ)-1/3) by linarith)
    nlinarith [hs,z]

end Erdos708
