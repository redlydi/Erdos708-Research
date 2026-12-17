import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.List.Induction

namespace Erdos708
open MeasureTheory Set Real
noncomputable section

/-- Prefix denominators in the consecutive-point density computation
of Arratia–Barbour–Tavaré, Lemma 7.1, at intensity parameter one. -/
def jointABTPrefixState (a : ℝ) (ys : List ℝ) : ℝ × ℝ :=
  ys.foldl (fun (s,p) y => (s+y,p*(s+y))) (a,1)

/-- The successive inner integrations over ordered positive rates in
the proof of the scale-invariant spacing lemma. -/
def jointABTInnerKernel (a : ℝ) (ys : List ℝ) : ℝ → ℝ :=
  ys.foldl (fun f y t => ∫ w in Ioi t, f w * exp (-y*w)) (fun w => exp (-a*w))

theorem joint_abt_prefix_state_sum (a : ℝ) (ys : List ℝ) :
    (jointABTPrefixState a ys).1=a+ys.sum := by
  induction ys using List.reverseRecOn with
  | nil => simp [jointABTPrefixState]
  | append_singleton ys y ih =>
    simp only [jointABTPrefixState,List.foldl_append,List.foldl_cons,List.foldl_nil,
      List.sum_append,List.sum_cons,List.sum_nil,add_zero] at *
    rw [ih,add_assoc]

theorem joint_abt_prefix_state_pos (a : ℝ) (ys : List ℝ) (ap : 0<a)
    (yn : ∀ y∈ys, 0≤y) :
    0<(jointABTPrefixState a ys).1 ∧ 0<(jointABTPrefixState a ys).2 := by
  induction ys using List.reverseRecOn with
  | nil => exact ⟨ap,zero_lt_one⟩
  | append_singleton ys y ih =>
    obtain ⟨sp,pp⟩ := ih (fun u hu => yn u (List.mem_append.mpr (Or.inl hu)))
    have yp := yn y (List.mem_append.mpr (Or.inr (by simp)))
    unfold jointABTPrefixState at *
    rw [List.foldl_append]
    change 0<(ys.foldl _ (a,1)).1+y ∧ 0<(ys.foldl _ (a,1)).2*((ys.foldl _ (a,1)).1+y)
    exact ⟨add_pos_of_pos_of_nonneg sp yp,mul_pos pp (add_pos_of_pos_of_nonneg sp yp)⟩

theorem joint_abt_inner_kernel_exp (a : ℝ) (ys : List ℝ) (ap : 0<a)
    (yn : ∀ y∈ys, 0≤y) (t : ℝ) :
    jointABTInnerKernel a ys t =
      exp (-(jointABTPrefixState a ys).1*t)/(jointABTPrefixState a ys).2 := by
  induction ys using List.reverseRecOn generalizing t with
  | nil => simp [jointABTPrefixState,jointABTInnerKernel]
  | append_singleton ys y ih =>
    have ns : ∀ u∈ys, 0≤u := fun u hu => yn u (List.mem_append.mpr (Or.inl hu))
    have y0 := yn y (List.mem_append.mpr (Or.inr (by simp)))
    let z := jointABTPrefixState a ys
    have zp := joint_abt_prefix_state_pos a ys ap ns
    have sz : 0<z.1+y := add_pos_of_pos_of_nonneg zp.1 y0
    rw [show jointABTInnerKernel a (ys++[y]) t =
      ∫ w in Ioi t, jointABTInnerKernel a ys w*exp (-y*w) by simp [jointABTInnerKernel,List.foldl_append]]
    have eq (w : ℝ) : jointABTInnerKernel a ys w*exp (-y*w) =
        exp (-(z.1+y)*w)/z.2 := by
      rw [ih ns w]
      change exp (-z.1*w)/z.2*exp (-y*w)=_
      rw [div_mul_eq_mul_div,← exp_add]
      congr 2
      ring
    simp_rw [eq]
    rw [integral_div]
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr sz)]
    rw [show jointABTPrefixState a (ys++[y])=(z.1+y,z.2*(z.1+y)) by simp [jointABTPrefixState,z,List.foldl_append]]
    change (-exp (-(z.1+y)*t)/(-(z.1+y)))/z.2=exp (-(z.1+y)*t)/(z.2*(z.1+y))
    rw [neg_div_neg_eq,div_div,mul_comm (z.1+y) z.2]

/-- The outer Gamma moment gives the squared final denominator. Thus
the theta=1 consecutive density has one reciprocal for each interior
point and an inverse square at the last point. -/
theorem joint_abt_consecutive_kernel_integral (a : ℝ) (ys : List ℝ) (y : ℝ)
    (ap : 0<a) (yn : ∀ u∈ys, 0≤u) (y0 : 0≤y) :
    (∫ w : ℝ in Ioi 0, w * jointABTInnerKernel a ys w * exp (-y*w)) =
      1 / ((jointABTPrefixState a ys).2 * ((jointABTPrefixState a ys).1+y)^2) := by
  let z := jointABTPrefixState a ys
  have zp := joint_abt_prefix_state_pos a ys ap yn
  have sz : 0<z.1+y := add_pos_of_pos_of_nonneg zp.1 y0
  have eq (w : ℝ) : w * jointABTInnerKernel a ys w * exp (-y*w) =
      (w * exp (-((z.1+y)*w)))/z.2 := by
    rw [joint_abt_inner_kernel_exp a ys ap yn]
    change w*(exp (-z.1*w)/z.2)*exp (-y*w)=_
    have e : -z.1*w + -y*w = -((z.1+y)*w) := by ring
    rw [mul_assoc,div_mul_eq_mul_div,← exp_add,e]
    rw [mul_div_assoc]
  simp_rw [eq]
  rw [integral_div]
  have gg := integral_rpow_mul_exp_neg_mul_Ioi (show (0:ℝ)<2 by norm_num) sz
  rw [show (2:ℝ)-1=1 by norm_num] at gg
  have g2 : Gamma (2:ℝ)=1 := by simpa using Gamma_nat_eq_factorial 1
  simp only [rpow_one,rpow_two,g2,mul_one] at gg
  rw [gg]
  change ((1/(z.1+y))^2)/z.2=1/(z.2*(z.1+y)^2)
  rw [div_pow,one_pow,div_div,mul_comm ((z.1+y)^2) z.2]

end
end Erdos708
