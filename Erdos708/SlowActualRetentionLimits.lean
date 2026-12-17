import Erdos708.SlowActualSource
import Erdos708.SlowActualReserve
import Erdos708.SlowParameterBudgets

namespace Erdos708
open Finset Filter
noncomputable section

/-!
Source: `reports/03-transfer/erdos708-slow-density-and-fixed-gap.md`,
§2, final paragraph, and §3, the two source exceptions and the long-bank
scale preceding saturation.  Normalize the already established finite
source-price estimates by the actual source size.  The only limit variable
is x = log (1+t); the ambient length ranges over all t ≤ 2 log log M.

The factor two used for the floored cutoff is the only adjustment to the
written real-cutoff estimates.  It does not change their vanishing-price
conclusion.  This file is a candidate pending GitHub CI; no local Lean
 compilation or foundational audit was run while preparing it.
-/

set_option maxHeartbeats 800000 in
private theorem slow_eventual_actual_retention_error (ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ (M : ℕ) (A : Finset ℕ),
      1 < M → A.Nonempty →
      Real.exp x-1 = Real.log ((M:ℝ)/A.card) →
      Real.exp x-1 ≤ 2*Real.log (Real.log (M:ℝ)) →
      let U := ⌊Real.exp (Real.log (M:ℝ)/(Real.exp x)^3)⌋₊
      let y := Real.log (M:ℝ)/(2*Real.log (U:ℝ))
      (M:ℝ)/U*(Real.exp 1*8+Real.log (U:ℝ)+1)+
        (M:ℝ)*Real.exp (8*Real.exp 1-y)*(y+1) ≤ ε*(A.card:ℝ) := by
  let C := Real.exp 1*8
  let K := 2*(C+3)+2*Real.exp C
  have cn : 0 ≤ C := by dsimp [C]; positivity
  filter_upwards [slow_eventual_actual_source_cutoff,
    slow_eventual_parameter_limits 1 8 zero_lt_one (by norm_num),
    eventually_ge_atTop (10:ℝ),eventually_ge_atTop (K/ε)] with x scales limits x10 xe
  intro M A mp ne deficit range U y
  let B := Real.exp x
  let t := B-1
  let L := Real.log (M:ℝ)
  let V := L/B^3
  let n := (A.card:ℝ)
  have bp : 0 < B := Real.exp_pos _
  have mr : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have lp : 0 < L := Real.log_pos (by exact_mod_cast mp)
  have vp : 0 < V := by dsimp [V]; positivity
  have np : 0 < n := by
    change 0 < (A.card:ℝ)
    exact_mod_cast Finset.card_pos.mpr ne
  obtain ⟨_um,hu,ul⟩ := scales M mp range
  have up : 0 < U := by omega
  have ur : 0 < (U:ℝ) := Nat.cast_pos.mpr up
  have u2 : (2:ℝ) ≤ U := by exact_mod_cast hu
  have logup : 0 < Real.log (U:ℝ) := by linarith only [ul]
  have upper : (U:ℝ) ≤ Real.exp V := Nat.floor_le (Real.exp_pos _).le
  have logupper : Real.log (U:ℝ) ≤ V := by
    have h := Real.log_le_log ur upper
    simpa only [Real.log_exp] using h
  have floor : Real.exp V < (U:ℝ)+1 := Nat.lt_floor_add_one _
  have floorDouble : Real.exp V ≤ 2*(U:ℝ) := by linarith only [floor,u2]
  have inverse : 1/(U:ℝ) ≤ 2*Real.exp (-V) := by
    calc
      1/(U:ℝ) ≤ 2/Real.exp V :=
        (div_le_div_iff₀ ur (Real.exp_pos _)).mpr (by linarith only [floorDouble])
      _ = _ := by rw [Real.exp_neg]; ring
  have xt : x ≤ t := by
    have h := Real.add_one_le_exp x
    change x+1 ≤ B at h
    dsimp only [t]
    linarith only [h]
  have cut : 8*Real.log L ≤ V := (limits L lp range).2.2.1
  have firstExponent : t-V/2 ≤ -x := by
    change t ≤ 2*Real.log L at range
    dsimp only [t,B,V,L] at cut range xt ⊢
    linarith only [cut,range,xt]
  have b11 : 11 ≤ B := by
    have h := Real.add_one_le_exp x
    change x+1 ≤ B at h
    linarith only [x10,h]
  have b8 : 8 ≤ B^2 := by nlinarith only [b11,sq_nonneg (B-11)]
  have cube : 8*B ≤ B^3 := by
    have h := mul_le_mul_of_nonneg_right b8 bp.le
    nlinarith only [h]
  have lowerY : B^3/2 ≤ y := by
    change B^3/2 ≤ L/(2*Real.log (U:ℝ))
    apply (le_div_iff₀ (show 0 < 2*Real.log (U:ℝ) by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left logupper (pow_pos bp 3).le
    have eq : B^3*V = L := by
      dsimp only [V]
      field_simp [bp.ne'] <;> ring
    rw [eq] at h
    nlinarith only [h]
  have secondExponent : t-y/2 ≤ -x := by
    have tb : t ≤ B := by dsimp only [t]; linarith
    have xb : x ≤ B := xt.trans tb
    linarith only [lowerY,cube,tb,xb]
  have count : (M:ℝ) = n*Real.exp t := by
    have h : Real.exp t = (M:ℝ)/n := by
      rw [show t = Real.log ((M:ℝ)/A.card) from deficit]
      exact Real.exp_log (div_pos mr np)
    calc
      (M:ℝ) = ((M:ℝ)/n)*n := by field_simp [np.ne'] <;> ring
      _ = n*Real.exp t := by rw [h]; ring
  have numerator : C+Real.log (U:ℝ)+1 ≤ (C+3)*Real.exp (V/2) := by
    have linear := Real.add_one_le_exp (V/2)
    have unit : 1 ≤ Real.exp (V/2) := Real.one_le_exp (by positivity)
    have constant := mul_le_mul_of_nonneg_left unit (show 0 ≤ C+1 by positivity)
    nlinarith only [linear,constant,logupper]
  have external : (M:ℝ)/U*(C+Real.log (U:ℝ)+1) ≤
      2*(C+3)*n*Real.exp (-x) := by
    calc
      (M:ℝ)/U*(C+Real.log (U:ℝ)+1) =
          ((M:ℝ)*(1/(U:ℝ)))*(C+Real.log (U:ℝ)+1) := by ring
      _ ≤ ((M:ℝ)*(2*Real.exp (-V)))*((C+3)*Real.exp (V/2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left inverse mr.le) numerator
          (by linarith only [ul,cn]) (by positivity)
      _ = 2*(C+3)*(M:ℝ)*Real.exp (-V/2) := by
        rw [show -V/2 = -V+V/2 by ring,Real.exp_add]
        ring
      _ = 2*(C+3)*n*Real.exp (t-V/2) := by
        rw [count,show t-V/2 = t+(-V/2) by ring,Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr firstExponent) (by positivity)
  have linearY : y+1 ≤ 2*Real.exp (y/2) := by
    linarith only [Real.add_one_le_exp (y/2)]
  have smooth : (M:ℝ)*Real.exp (C-y)*(y+1) ≤
      2*Real.exp C*n*Real.exp (-x) := by
    calc
      (M:ℝ)*Real.exp (C-y)*(y+1) ≤
          (M:ℝ)*Real.exp (C-y)*(2*Real.exp (y/2)) :=
        mul_le_mul_of_nonneg_left linearY (by positivity)
      _ = 2*(M:ℝ)*Real.exp (C-y/2) := by
        rw [show C-y/2 = (C-y)+y/2 by ring,Real.exp_add]
        ring
      _ = 2*Real.exp C*n*Real.exp (t-y/2) := by
        rw [count,show C-y/2 = C+(-y/2) by ring,
          show t-y/2 = t+(-y/2) by ring,Real.exp_add,Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr secondExponent) (by positivity)
  have small : K*Real.exp (-x) ≤ ε := by
    have threshold := (div_le_iff₀ ep).mp xe
    have xb : x ≤ B := by linarith only [Real.add_one_le_exp x]
    have bound : K ≤ ε*B := by
      linarith only [threshold,mul_le_mul_of_nonneg_left xb ep.le]
    calc
      K*Real.exp (-x) = K/B := by dsimp only [B]; rw [Real.exp_neg]; ring
      _ ≤ ε := (div_le_iff₀ bp).mpr bound
  have total : (M:ℝ)/U*(C+Real.log (U:ℝ)+1)+
      (M:ℝ)*Real.exp (C-y)*(y+1) ≤ ε*n := by
    calc
      _ ≤ 2*(C+3)*n*Real.exp (-x)+2*Real.exp C*n*Real.exp (-x) :=
        add_le_add external smooth
      _ = (K*Real.exp (-x))*n := by dsimp only [K]; ring
      _ ≤ ε*n := mul_le_mul_of_nonneg_right small np.le
  simpa only [C,mul_comm (Real.exp 1) 8] using total

/-- §3: the actual long-bank scale fits every retained profile.  The
ambient length is uniform over the original deficit range. -/
theorem slow_eventual_actual_retained_long_scale :
    ∀ᶠ x : ℝ in atTop, ∀ (M a : ℕ), 1 < M → 0 < a →
      Real.exp x-1 ≤ 2*Real.log (Real.log (M:ℝ)) →
      let U := ⌊Real.exp (Real.log (M:ℝ)/(Real.exp x)^3)⌋₊
      (slowActualProfile U a)^2 ≤ M →
      Real.exp (200*x*Real.log (U:ℝ))^2 ≤ (M:ℝ)/slowActualProfile U a := by
  filter_upwards [slow_eventual_boundary_cutoff_scales,
    slow_eventual_actual_source_cutoff] with x boundary scales
  intro M a mp ap range U hs
  obtain ⟨_um,hu,_ul⟩ := scales M mp range
  have up : 0 < U := by omega
  have lp : 0 < Real.log (M:ℝ) := Real.log_pos (by exact_mod_cast mp)
  have hp : 0 < slowActualProfile U a := (slowActualProfile_spec U a ap).1
  have data := boundary M (slowActualProfile U a) U mp hp hs up range
    (Nat.floor_le (Real.exp_pos _).le)
  let P₀ := Real.exp (Real.log (M:ℝ)*(1/x^2)/4)
  have p1 : 1 ≤ P₀ := Real.one_le_exp (by positivity)
  calc
    Real.exp (200*x*Real.log (U:ℝ))^2 ≤ P₀^2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le data.2.2 2
    _ ≤ P₀^3 := pow_le_pow_right₀ p1 (by decide : 2 ≤ 3)
    _ ≤ (M:ℝ)/slowActualProfile U a := data.2.1

/-- §§2–3: delete only the actual external-square and large-profile
source classes.  Their full actual capped price is at most ε times the
original source size, and every retained row satisfies the long-bank
scale used for saturation and the unsaturated penalty budget.  Targets
are unrestricted, and no independent ambient-length limit is assumed. -/
theorem slow_eventual_actual_source_retention (ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ (s M : ℕ) (A : Finset ℕ) (z : ℕ → ℝ),
      A ⊆ window 0 M → 2*A.card ≤ M → A.Nonempty →
      Real.exp x-1 = Real.log ((M:ℝ)/A.card) →
      Real.exp x-1 ≤ 2*Real.log (Real.log (M:ℝ)) →
      (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) →
      0 ≤ objective A (window s M) (slowActualLoad M z) →
      let U := ⌊Real.exp (Real.log (M:ℝ)/(Real.exp x)^3)⌋₊
      let D := A.filter (fun a => (slowActualProfile U a)^2 ≤ M ∧
        ∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a)
      D ⊆ A ∧ (∑ a ∈ A\D, slowActualLoad M z a) ≤ ε*(A.card:ℝ) ∧
        ∀ a ∈ D, (slowActualProfile U a)^2 ≤ M ∧
          (∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a) ∧
          Real.exp (200*x*Real.log (U:ℝ))^2 ≤ (M:ℝ)/slowActualProfile U a := by
  classical
  filter_upwards [slow_eventual_actual_retention_error ε ep,
    slow_eventual_actual_retained_long_scale,
    slow_eventual_actual_source_cutoff] with x error long scales
  intro s M A z src half ne deficit range price good U D
  have mp : 1 < M := by have np := Finset.card_pos.mpr ne; omega
  obtain ⟨_um,hu,ul⟩ := scales M mp range
  have up : 0 < U := by omega
  have retained := slow_actual_source_retention s M U A z (by omega) up ul
    src half ne price good
  refine ⟨filter_subset _ _,retained.1.trans (error M A mp ne deficit range),?_⟩
  intro a ad
  obtain ⟨hs,sf⟩ := retained.2.1 a ad
  have ap : 0 < a := (mem_Ioc.mp (src (filter_subset _ _ ad))).1
  exact ⟨hs,sf,long M a mp ap range hs⟩

end
end Erdos708
