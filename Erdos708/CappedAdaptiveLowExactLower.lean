import Erdos708.CappedActualLowBoundaryScales
import Erdos708.CappedAdaptiveRootUnion

namespace Erdos708
open Finset Filter Real
noncomputable section

/-- §7: the actual cubic low-rank anchor banks are long enough for the
fixed-depth single-bank lower estimate, even when some pairs are short. -/
theorem capped_actual_adaptive_low_exact_bank_lower :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      ∀ (s h d : ℕ), 0<h → 0<d →
      let N := (M:ℝ)/h
      let U := cappedAdaptiveU M A
      (M:ℝ)^(1/5:ℝ)≤N →
      (d:ℝ)^3≤N^2 →
      let Pu := ∏ p∈primesTo U, (1-1/(p:ℝ))
      (1/4:ℝ)*((M:ℝ)/↑(h*d)*Pu)≤((cappedActualExactBank s M (h*d) U).card:ℝ) := by
  filter_upwards [eventually_ge_atTop (2:ℕ),
    capped_actual_adaptive_V_budget (1/63000:ℝ) (by norm_num),
    capped_actual_adaptive_low_boundary_scales,capped_actual_adaptive_fixed_depth_bank_lower]
    with M hm small geometry low
  intro A range lower s h d hp dp N U retained cube Pu
  let L := log (M:ℝ)
  let V := cappedAdaptiveV M A
  have mr : (0:ℝ)<M := Nat.cast_pos.mpr (by omega)
  have Lp : 0<L := log_pos (by exact_mod_cast (show 1<M by omega))
  have vl : V≤L/63000 := by
    have hh := (div_le_iff₀ Lp).mp (small A range)
    linarith only [hh]
  have ul : (U:ℝ)≤exp (L/63000) :=
    (Nat.floor_le (exp_pos V).le).trans (exp_le_exp.mpr vl)
  have length := (geometry A range h d d hp dp le_rfl retained cube).2
  have enough : (U:ℝ)^4200≤(M:ℝ)/↑(h*d) := calc
    _ ≤ (exp (L/63000))^4200 := pow_le_pow_left₀ (Nat.cast_nonneg _) ul 4200
    _ = exp (L/15) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
    _ ≤ _ := length
  have H1 : 1≤(M:ℝ)/↑(h*d:ℕ) := (one_le_exp (by positivity : 0≤L/15)).trans length
  have kp := Nat.mul_pos hp dp
  have kmr : (↑(h*d:ℕ):ℝ)≤(M:ℝ) := by simpa only [one_mul] using (le_div_iff₀ (Nat.cast_pos.mpr kp)).mp H1
  exact low A range lower s (h*d) kp (by exact_mod_cast kmr) enough

end
end Erdos708
