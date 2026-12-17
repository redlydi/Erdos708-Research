import Erdos708.JointABTScaleMass
import Mathlib.Algebra.Order.Archimedean.Basic

namespace Erdos708
open MeasureTheory Set Real
open scoped ENNReal
noncomputable section

def jointABTDyadicRate (k : ℤ) : Set ℝ := Ioc ((2:ℝ)^k) ((2:ℝ)^(k+1))
def jointABTDyadicPlane (k : ℤ) : Set (ℝ×ℝ) := Prod.fst ⁻¹' jointABTDyadicRate k

theorem joint_abt_dyadic_rate_union : (⋃ k : ℤ, jointABTDyadicRate k)=Ioi 0 := by
  ext x
  constructor
  · intro hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    exact (zpow_pos (by norm_num : (0:ℝ)<2) _).trans hk.1
  · intro xp
    let u := log x/log 2
    let n : ℤ := ⌈u⌉
    let k : ℤ := n-1
    have e : k+1=n := by dsimp [k]; omega
    have lo : (k:ℝ)<u := by
      have h := Int.ceil_lt_add_one u
      change ((n:ℤ):ℝ)<u+1 at h
      push_cast [k]
      linarith only [h]
    have hi : u≤(n:ℝ) := Int.le_ceil u
    have Lp : 0<log (2:ℝ) := log_pos (by norm_num)
    have low : (k:ℝ)*log 2<log x := (lt_div_iff₀ Lp).mp lo
    have up : log x≤(n:ℝ)*log 2 := (div_le_iff₀ Lp).mp hi
    have pow (j : ℤ) : (2:ℝ)^j=exp ((j:ℝ)*log 2) := by
      rw [← rpow_intCast, rpow_def_of_pos (by norm_num : (0:ℝ)<2),mul_comm]
    refine mem_iUnion.mpr ⟨k,?_⟩
    change (2:ℝ)^k<x ∧ x≤(2:ℝ)^(k+1)
    rw [e,pow,pow,← exp_log (show 0<x from xp)]
    exact ⟨exp_lt_exp.mpr low,exp_le_exp.mpr up⟩

theorem joint_abt_dyadic_rate_pairwise :
    Pairwise (fun i j => Disjoint (jointABTDyadicRate i) (jointABTDyadicRate j)) := by
  intro i j ij
  rw [Set.disjoint_left]
  intro x hx hy
  have H (k l : ℤ) (kl : k<l) (h1 : x∈jointABTDyadicRate k)
      (h2 : x∈jointABTDyadicRate l) : False := by
    have pw : (2:ℝ)^(k+1)≤(2:ℝ)^l :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact (not_lt_of_ge ((show x≤(2:ℝ)^(k+1) from h1.2).trans pw)) h2.1
  rcases lt_or_gt_of_ne ij with hi|hj
  · exact H i j hi hx hy
  · exact H j i hj hy hx

theorem joint_abt_dyadic_planar_disjoint :
    Pairwise (fun i j => Disjoint (jointABTDyadicPlane i) (jointABTDyadicPlane j)) := by
  intro i j ij
  exact (joint_abt_dyadic_rate_pairwise ij).preimage Prod.fst

/-- Decompose the sigma-finite planar intensity into disjoint dyadic
rate charts before forming the product of finite Poisson configurations. -/
theorem joint_abt_planar_intensity_sum :
    Measure.sum (fun k : ℤ => (jointABTPlanarTail 0).restrict (jointABTDyadicPlane k)) =
      jointABTPlanarTail 0 := by
  have union : (⋃ k : ℤ, jointABTDyadicPlane k)=Prod.fst ⁻¹' Ioi (0:ℝ) := by
    simp only [jointABTDyadicPlane, ← preimage_iUnion,joint_abt_dyadic_rate_union]
  rw [← Measure.restrict_iUnion joint_abt_dyadic_planar_disjoint
    (fun k => measurable_fst measurableSet_Ioc),union]
  refine Measure.restrict_eq_self_of_ae_mem ?_
  have ph : (jointABTPlanarTail 0) (Prod.fst ⁻¹' (Ioi (0:ℝ))ᶜ)=0 := by
    rw [← Measure.map_apply measurable_fst measurableSet_Ioi.compl,joint_abt_planar_full_fst]
    unfold jointABTProjectedTail
    rw [withDensity_apply _ measurableSet_Ioi.compl,Measure.restrict_restrict measurableSet_Ioi.compl,
      compl_inter_self,Measure.restrict_empty,lintegral_zero_measure]
  rw [ae_iff]
  simpa only [preimage_compl] using ph

/-- A normalized dyadic planar rate chart is a probability measure. -/
def jointABTPlanarChartMeasure (k : ℤ) : Measure (ℝ×ℝ) :=
  (ENNReal.ofReal (log 2))⁻¹ • (jointABTPlanarTail 0).restrict (jointABTDyadicPlane k)

instance joint_abt_planar_chart_probability (k : ℤ) :
    IsProbabilityMeasure (jointABTPlanarChartMeasure k) := by
  constructor
  rw [jointABTPlanarChartMeasure,Measure.smul_apply,Measure.restrict_apply_univ]
  change (ENNReal.ofReal (log 2))⁻¹*
    jointABTPlanarTail 0 (Prod.fst ⁻¹' Ioc ((2:ℝ)^k) ((2:ℝ)^(k+1)))=1
  rw [joint_abt_dyadic_rate_chart_mass,ENNReal.inv_mul_cancel]
  · exact ne_of_gt (ENNReal.ofReal_pos.mpr (log_pos (by norm_num)))
  · exact ENNReal.ofReal_ne_top

end
end Erdos708
