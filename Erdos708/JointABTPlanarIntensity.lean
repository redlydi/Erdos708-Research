import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

namespace Erdos708
open MeasureTheory Set Real
noncomputable section

/-- The planar intensity from ABT Lemma 7.1 at parameter one,
restricted to rates w>c. This is an intensity measure, not a law
of point configurations. -/
def jointABTPlanarTail (c : ℝ) : Measure (ℝ×ℝ) :=
  (((volume : Measure ℝ).restrict (Ioi c)).prod (volume.restrict (Ioi 0))).withDensity
    (fun p => ENNReal.ofReal (exp (-(p.1*p.2))))

/-- Both projections of the full planar intensity have density dx/x;
the rate-tail projection has density exp(-cx) dx/x. -/
def jointABTProjectedTail (c : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (exp (-(c*x))/x))

private theorem abt_planar_density_measurable :
    Measurable (fun p : ℝ×ℝ => ENNReal.ofReal (exp (-(p.1*p.2)))) :=
  ENNReal.measurable_ofReal.comp (by fun_prop)

private theorem abt_exp_mass (a c : ℝ) (ap : 0<a) :
    (∫⁻ w : ℝ in Ioi c, ENNReal.ofReal (exp (-(w*a)))) =
      ENNReal.ofReal (exp (-(c*a))/a) := by
  have Eq (w : ℝ) : -(w*a)=(-a)*w := by ring
  simp_rw [Eq]
  have i := integrableOn_exp_mul_Ioi (a:=-a) (neg_lt_zero.mpr ap) c
  rw [← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ (fun _ => (exp_pos _).le))]
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr ap)]
  rw [neg_div_neg_eq]

theorem joint_abt_planar_tail_snd (c : ℝ) :
    (jointABTPlanarTail c).map Prod.snd=jointABTProjectedTail c := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs]
  unfold jointABTPlanarTail jointABTProjectedTail
  rw [withDensity_apply _ (measurable_snd hs),withDensity_apply _ hs]
  have e : Prod.snd ⁻¹' s = (univ : Set ℝ) ×ˢ s := by ext p; simp
  rw [e,← Measure.prod_restrict,Measure.restrict_univ,lintegral_prod_symm' _ abt_planar_density_measurable]
  apply lintegral_congr_ae
  have ae : ∀ᵐ y ∂((volume.restrict (Ioi 0)).restrict s), y∈Ioi (0:ℝ) := by
    rw [Measure.restrict_restrict hs]
    filter_upwards [ae_restrict_mem (μ:=volume) (hs.inter measurableSet_Ioi)] with y hy
    exact hy.2
  filter_upwards [ae] with y yp
  exact abt_exp_mass y c yp

theorem joint_abt_planar_full_fst :
    (jointABTPlanarTail 0).map Prod.fst=jointABTProjectedTail 0 := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs]
  unfold jointABTPlanarTail jointABTProjectedTail
  rw [withDensity_apply _ (measurable_fst hs),withDensity_apply _ hs]
  have e : Prod.fst ⁻¹' s = s ×ˢ (univ : Set ℝ) := by ext p; simp
  rw [e,← Measure.prod_restrict,Measure.restrict_univ,lintegral_prod _ abt_planar_density_measurable.aemeasurable]
  apply lintegral_congr_ae
  have ae : ∀ᵐ w ∂((volume.restrict (Ioi 0)).restrict s), w∈Ioi (0:ℝ) := by
    rw [Measure.restrict_restrict hs]
    filter_upwards [ae_restrict_mem (μ:=volume) (hs.inter measurableSet_Ioi)] with w hw
    exact hw.2
  filter_upwards [ae] with w wp
  simpa only [mul_comm w] using abt_exp_mass w 0 wp

end
end Erdos708
