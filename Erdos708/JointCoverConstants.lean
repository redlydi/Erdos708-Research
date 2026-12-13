import Erdos708.WeightedExponential
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Erdos708
open Finset

noncomputable section

def jointGrid (d m : ℕ) : ℝ :=
  ∑ i ∈ range m, ∑ j ∈ range (m-i), 1/((2*(d+i)*(d+j):ℕ):ℝ)

private def jointGridUnits (d m : ℕ) : ℕ :=
  (range m).sum fun i => (range (m-i)).sum fun j => (1000000000/(2*(d+i)*(d+j))+1 : ℕ)

private theorem grid_cell_bound (d i j : ℕ) (dp : 0 < d) :
    (1:ℝ)/((2*(d+i)*(d+j):ℕ):ℝ) ≤
      (((1000000000/(2*(d+i)*(d+j))+1):ℕ):ℝ)/1000000000 := by
  let D := 2*(d+i)*(d+j)
  have pp : 0 < D := by dsimp [D]; positivity
  have h : 1000000000 ≤ D*(1000000000/D+1) := by
    have a := Nat.div_add_mod 1000000000 D
    have b := Nat.mod_lt 1000000000 pp
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have h' : (1000000000:ℝ) ≤ (D:ℝ)*((1000000000/D+1:ℕ):ℝ) := by exact_mod_cast h
  change (1:ℝ)/(D:ℝ) ≤ ((1000000000/D+1:ℕ):ℝ)/1000000000
  exact (div_le_div_iff₀ (by exact_mod_cast pp : (0:ℝ)<D) (by norm_num)).mpr (by
    nlinarith only [h'])

private theorem joint_grid_scaled_bound (d m : ℕ) (dp : 0 < d) :
    jointGrid d m ≤ (jointGridUnits d m:ℝ)/1000000000 := by
  unfold jointGrid jointGridUnits
  push_cast
  simp only [div_eq_mul_inv,sum_mul]
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,div_eq_mul_inv] using grid_cell_bound d i j dp

private theorem exp_grid_bound (x : ℝ) (xp : 0 ≤ x) :
    (1+x/128)^128 ≤ Real.exp x := by
  have a : 1+x/128 ≤ Real.exp (x/128) := by simpa [add_comm] using Real.add_one_le_exp (x/128)
  have b := pow_le_pow_left₀ (by positivity : 0 ≤ 1+x/128) a 128
  rw [← Real.exp_nat_mul] at b
  norm_num at b
  convert b using 1 <;> ring

private theorem log_grid_bound (r x : ℝ) (rp : 0 < r) (xp : 0 ≤ x)
    (h : r < (1+x/128)^128) : Real.log r < x :=
  (Real.log_lt_iff_lt_exp rp).2 (h.trans_le (exp_grid_bound x xp))

set_option maxRecDepth 80000
set_option maxHeartbeats 30000000

theorem joint_cover_grid_bounds :
    jointGrid 64 64 < 155/1000 ∧ jointGrid 64 128 < 415/1000 ∧
    jointGrid 128 264 < 428/1000 ∧ jointGrid 128 136 < 168/1000 := by
  have a : jointGridUnits 64 64 = 150858132 := by decide +kernel
  have b : jointGridUnits 64 128 = 412572904 := by decide +kernel
  have c : jointGridUnits 128 264 = 426608579 := by decide +kernel
  have d : jointGridUnits 128 136 = 163746738 := by decide +kernel
  refine ⟨?_,?_,?_,?_⟩
  · refine (joint_grid_scaled_bound 64 64 (by decide)).trans_lt ?_
    rw [a]
    norm_num
  · refine (joint_grid_scaled_bound 64 128 (by decide)).trans_lt ?_
    rw [b]
    norm_num
  · refine (joint_grid_scaled_bound 128 264 (by decide)).trans_lt ?_
    rw [c]
    norm_num
  · refine (joint_grid_scaled_bound 128 136 (by decide)).trans_lt ?_
    rw [d]
    norm_num

theorem joint_cover_log_constants :
    Real.log (3/2) < 41/100 ∧
    Real.log (35/33)+Real.log (34/33) < 91/1000 ∧
    Real.log (34/33)+Real.log (51/50) < 51/1000 ∧
    Real.log (35/33) < 60/1000 ∧ Real.log (50/33) < 417/1000 := by
  refine ⟨log_grid_bound _ _ (by norm_num) (by norm_num) (by norm_num),?_,?_,
    log_grid_bound _ _ (by norm_num) (by norm_num) (by norm_num),
    log_grid_bound _ _ (by norm_num) (by norm_num) (by norm_num)⟩
  · rw [← Real.log_mul (by norm_num : (35/33:ℝ) ≠ 0) (by norm_num : (34/33:ℝ) ≠ 0)]
    exact log_grid_bound _ _ (by norm_num) (by norm_num) (by norm_num)
  · rw [← Real.log_mul (by norm_num : (34/33:ℝ) ≠ 0) (by norm_num : (51/50:ℝ) ≠ 0)]
    exact log_grid_bound _ _ (by norm_num) (by norm_num) (by norm_num)

theorem joint_cover_original_reserves (J23 J24 J34 : ℝ)
    (a : J23 < 155/1000) (b : J24 < 415/1000) (c : J34 ≤ 1/36) :
    101/13500 < 4/15-3*J24/5-11*J34/30 ∧
    81/4000 < (1-Real.log (3/2))/10-J23/4 := by
  have h := joint_cover_log_constants.1
  constructor <;> linarith only [a,b,c,h]

theorem joint_cover_strengthened_reserves (J2 J3 J2' : ℝ)
    (a : J2 < 428/1000) (b : J3 ≤ (35/33)^3/36) (c : J2' < 168/1000) :
    let l4 := (91/1000:ℝ)
    let l5 := (51/1000:ℝ)
    let l6 := (60/1000:ℝ)
    let μ := (417/1000:ℝ)
    3/1000 < 5/18-11*J2/18-3*J3/8-l4^2/12-l5^3/8-l6^4/24 ∧
    5/1000 < (1-μ)/12-J2'/4-3*l5^2/8 := by
  dsimp only
  constructor <;> linarith only [a,b,c]

theorem stage4_band_constant_margin :
    ((20:ℚ)+20*3^19)*(6/5)^20/(Nat.factorial 20:ℚ) =
      9882774349046208/26980173587799072265625 ∧
    ((20:ℝ)+20*3^19)*(6/5)^20/(Nat.factorial 20:ℝ) < 1/1000000 ∧
    (6:ℝ)/103*(1-Real.log 2)^2-((20:ℝ)+20*3^19)*(6/5)^20/(Nat.factorial 20:ℝ) > 1/200 := by
  refine ⟨by norm_num [Nat.factorial],by norm_num [Nat.factorial],?_⟩
  have a : Real.log 2 < (7:ℝ)/10 :=
    log_grid_bound _ _ (by norm_num) (by norm_num) (by norm_num)
  have b : (3/10:ℝ)^2 ≤ (1-Real.log 2)^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1-Real.log 2-3/10 by linarith)
      (show 0 ≤ 1-Real.log 2+3/10 by linarith)]
  norm_num [Nat.factorial]
  nlinarith only [b]

theorem stage4_projection_obstruction_margin :
    (Real.log (37/36))^2*(1/100)/8-5*(1/100)^5/120 > (0:ℝ) := by
  have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 36/37)
  have e : Real.log (36/37) = -Real.log (37/36) := by
    rw [← Real.log_inv]
    congr 1
    norm_num
  rw [e] at a
  have b : (1/37:ℝ)^2 ≤ (Real.log (37/36))^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ Real.log (37/36)-1/37 by linarith)
      (show 0 ≤ Real.log (37/36)+1/37 by linarith)]
  nlinarith only [b]

/-- §4.1–4.2, the strict analytic margins in the two original arithmetic
obstructions. The first is the fourth-order Taylor remainder, not a
numerical approximation. The second is the exact heavy/light separation. -/
theorem joint_arithmetic_obstruction_margins (x : ℝ) (xp : 0 < x) :
    (3:ℝ)*x^2/10-x^3/15 < 4*x/5-1+Real.exp (-x)*(1+x/5) ∧
    (26:ℝ)/100*(Real.log (37/36))^2/2 > 1/400000 := by
  let g₀ := fun t : ℝ => 4/5*t+(-1)+Real.exp (-t)*(1/5*t+1)-3/10*t^2+1/15*t^3
  let g₁ := fun t : ℝ => 4/5-Real.exp (-t)*(1/5*t+4/5)-3/5*t+1/5*t^2
  let g₂ := fun t : ℝ => Real.exp (-t)*(1/5*t+3/5)-3/5+2/5*t
  let g₃ := fun t : ℝ => -(Real.exp (-t)*(1/5*t+2/5))+2/5
  let g₄ := fun t : ℝ => Real.exp (-t)*(1/5*t+1/5)
  have lin (a b t : ℝ) : HasDerivAt (fun z : ℝ => a*z+b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  have ex (t : ℝ) : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-t)) t := by
    convert (Real.hasDerivAt_exp (-t)).comp t ((hasDerivAt_id t).neg) using 1 <;> (simp [id_eq,Function.comp_def,mul_neg] <;> ring)
  have p2 (a t : ℝ) : HasDerivAt (fun z : ℝ => a*z^2) (2*a*t) t := by
    convert ((hasDerivAt_id t).mul (hasDerivAt_id t)).const_mul a using 1 <;> simp only [id_eq] <;> ring
  have p3 (a t : ℝ) : HasDerivAt (fun z : ℝ => a*z^3) (3*a*t^2) t := by
    convert (((hasDerivAt_id t).mul (hasDerivAt_id t)).mul (hasDerivAt_id t)).const_mul a using 1 <;> simp only [id_eq] <;> ring
  have d₀ (t : ℝ) : HasDerivAt g₀ (g₁ t) t := by
    convert ((((lin (4/5) (-1) t).add ((ex t).mul (lin (1/5) 1 t))).sub
      (p2 (3/10) t)).add (p3 (1/15) t)) using 1 <;> simp [g₀,g₁] <;> ring
  have d₁ (t : ℝ) : HasDerivAt g₁ (g₂ t) t := by
    convert ((((hasDerivAt_const t (4/5:ℝ)).sub ((ex t).mul (lin (1/5) (4/5) t))).sub
      ((hasDerivAt_id t).const_mul (3/5))).add (p2 (1/5) t)) using 1 <;> simp [g₁,g₂] <;> ring
  have d₂ (t : ℝ) : HasDerivAt g₂ (g₃ t) t := by
    convert ((((ex t).mul (lin (1/5) (3/5) t)).sub_const (3/5)).add
      ((hasDerivAt_id t).const_mul (2/5))) using 1 <;> simp [g₂,g₃] <;> ring
  have d₃ (t : ℝ) : HasDerivAt g₃ (g₄ t) t := by
    convert (((ex t).mul (lin (1/5) (2/5) t)).neg.add_const (2/5)) using 1 <;> simp [g₃,g₄] <;> ring
  have step (f f' : ℝ → ℝ) (df : ∀ t, HasDerivAt f (f' t) t)
      (z : f 0=0) (hp : ∀ t, 0<t → 0<f' t) (t : ℝ) (tp : 0<t) : 0<f t := by
    have mono := strictMonoOn_of_deriv_pos (convex_Ici (0:ℝ))
      (fun y _ => (df y).continuousAt.continuousWithinAt) (fun y hy => by
        rw [interior_Ici] at hy
        rw [(df y).deriv]
        exact hp y hy)
    have h := mono (show (0:ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr (le_refl (0:ℝ))) (show t ∈ Set.Ici 0 from tp.le) tp
    rwa [z] at h
  have a₄ (t : ℝ) (tp : 0<t) : 0<g₄ t := by dsimp [g₄]; positivity
  have a₃ := step g₃ g₄ d₃ (by norm_num [g₃]) a₄
  have a₂ := step g₂ g₃ d₂ (by norm_num [g₂]) a₃
  have a₁ := step g₁ g₂ d₁ (by norm_num [g₁]) a₂
  have a₀ := step g₀ g₁ d₀ (by norm_num [g₀]) a₁ x xp
  constructor
  · dsimp [g₀] at a₀
    linarith only [a₀]
  · have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 36/37)
    have e : Real.log (36/37) = -Real.log (37/36) := by
      rw [← Real.log_inv]
      congr 1
      norm_num
    rw [e] at a
    have b : (1/37:ℝ)^2 ≤ (Real.log (37/36))^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ Real.log (37/36)-1/37 by linarith)
        (show 0 ≤ Real.log (37/36)+1/37 by linarith)]
    nlinarith only [b]

end

end Erdos708
