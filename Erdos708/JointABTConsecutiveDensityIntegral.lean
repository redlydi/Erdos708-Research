import Erdos708.JointABTConsecutiveVolume
import Erdos708.JointABTOrderedRateIntegral
import Erdos708.JointABTIncrementChart

namespace Erdos708
open MeasureTheory Set Real Finset
open scoped ENNReal
noncomputable section

/-- At fixed marks, the factorized volume integrand is exactly the
ordered-rate kernel times a constant location-tuple test. -/
theorem joint_abt_consecutive_volume_factor (n : ℕ)
    (g : (Fin (n+2)→ℝ)→ℝ≥0∞) (w y : Fin (n+1)→ℝ) (x : ℝ) :
    jointABTConsecutiveVolumeIntegrand n g w y x =
      jointABTOrderedRateIntegrand n x y w *
        g (jointABTSelectedPositions n (fun i => (w i,y i)) x) := by
  classical
  have E : jointABTSelectedOrdered n (fun i => (w i,y i)) ↔
      StrictAnti w ∧ 0<w (Fin.last n) := Iff.rfl
  by_cases h : StrictAnti w ∧ 0<w (Fin.last n)
  · unfold jointABTConsecutiveVolumeIntegrand jointABTOrderedRateIntegrand
    rw [if_pos (E.mpr h),if_pos h,← mul_assoc,← ENNReal.ofReal_prod_of_nonneg
      (fun i _ => (exp_pos (-(w i*y i))).le),← ENNReal.ofReal_mul (by positivity),
      ← exp_sum]
    congr 2
    rw [show exp (∑ i, -(w i*y i)) * (w (Fin.last n)*exp (-(w 0*x))) =
      w (Fin.last n)*(exp (∑ i, -(w i*y i))*exp (-(w 0*x))) by ring, ← exp_add]
    congr 2
    rw [Finset.sum_neg_distrib]
    ring
  · simp [jointABTConsecutiveVolumeIntegrand,jointABTOrderedRateIntegrand,E,h]

theorem joint_abt_ordered_rate_integral_positive_support (n : ℕ) (x : ℝ)
    (y : Fin (n+1)→ℝ) :
    (∫⁻ w, jointABTOrderedRateIntegrand n x y w
       ∂Measure.pi (fun _ : Fin (n+1) => volume.restrict (Ioi (0:ℝ)))) =
      jointABTOrderedRateIntegral n x y := by
  classical
  let S : Set (Fin (n+1)→ℝ) := Set.univ.pi (fun _ => Ioi 0)
  have sm : MeasurableSet S := MeasurableSet.univ_pi (fun _ => measurableSet_Ioi)
  change (∫⁻ w, jointABTOrderedRateIntegrand n x y w
    ∂Measure.pi (fun _ : Fin (n+1) => volume.restrict (Ioi (0:ℝ)))) =
    ∫⁻ w,jointABTOrderedRateIntegrand n x y w
  rw [← Measure.restrict_pi_pi (fun _ : Fin (n+1) => (volume : Measure ℝ))
    (fun _ => Ioi 0),←lintegral_indicator sm]
  apply lintegral_congr
  intro w
  by_cases h : w∈S
  · exact indicator_of_mem h _
  · rw [Set.indicator_apply,if_neg h]
    symm
    unfold jointABTOrderedRateIntegrand
    apply if_neg
    rintro ⟨so,lp⟩
    exact h (Set.mem_univ_pi.mpr fun i => lp.trans_le (so.antitone (Fin.le_last i)))


theorem joint_abt_selected_positions_increment_chart (n : ℕ)
    (x : ℝ) (y : Fin (n+1)→ℝ) (w : Fin (n+1)→ℝ) :
    jointABTSelectedPositions n (fun i => (w i,y i)) x = jointABTPositions (n+1) (x,y) := by
  classical
  funext i
  rw [joint_abt_positions_formula]
  unfold jointABTSelectedPositions
  congr 1
  let e : Fin i.val ↪ Fin (n+1) := Fin.castLEEmb (by omega)
  have E : Finset.univ.map e = (Finset.univ : Finset (Fin (n+1))).filter
      (fun j : Fin (n+1) => j.val < i.val) := by
    ext j
    rw [Finset.mem_map,Finset.mem_filter]
    constructor
    · rintro ⟨k,_,rfl⟩
      exact ⟨Finset.mem_univ _,k.isLt⟩
    · rintro ⟨_,h⟩
      exact ⟨⟨j.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩
  rw [← E,Finset.sum_map]
  rfl

/-- The measured ordered deletion test already has the exact consecutive
density. The separate deterministic step identifies this test with the
sum over all actual consecutive positions of the planar process. -/
theorem joint_abt_ordered_mecke_has_consecutive_density (n : ℕ)
    (g : (Fin (n+2)→ℝ)→ℝ≥0∞) (gm : Measurable g) :
    (∫⁻ q, abtOrderedDelete (n+1) (jointABTConsecutiveDeleteTest n g) q ∂jointABTPlanarLaw) =
      ∫⁻ b, g b ∂volume.withDensity (jointABTConsecutiveDensity n) := by
  classical
  rw [joint_abt_consecutive_mecke_integrate_rates_last n g gm,← joint_abt_ordered_rate_test_integral n g gm]
  let I : Set ℝ := Ioi 0
  let Y := Fin (n+1)→ℝ
  let S : Set Y := univ.pi (fun _ => I)
  let A : Set (ℝ×Y) := I ×ˢ S
  let f (z : ℝ×Y) := ∫⁻ w : Fin (n+1)→ℝ,
    g (jointABTPositions (n+1) z)*jointABTOrderedRateIntegrand n z.1 z.2 w
  have sm : MeasurableSet S := MeasurableSet.univ_pi (fun _=>measurableSet_Ioi)
  have am : MeasurableSet A := measurableSet_Ioi.prod sm
  have hf : Measurable (fun z : (ℝ×Y)×Y =>
      g (jointABTPositions (n+1) z.1)*jointABTOrderedRateIntegrand n z.1.1 z.1.2 z.2) := by
    apply Measurable.mul
    · exact gm.comp ((joint_abt_positions_volume (n+1)).measurable.comp measurable_fst)
    · unfold jointABTOrderedRateIntegrand
      have O : MeasurableSet {z : (ℝ×Y)×Y | StrictAnti z.2 ∧ 0<z.2 (Fin.last n)} := by
        have ant : MeasurableSet {w : Y | StrictAnti w} := by
          rw [show {w : Y | StrictAnti w} = ⋂ i : Fin (n+1), ⋂ j : Fin (n+1),
            ⋂ (_h : i<j), {w : Y | w j<w i} by ext w; simp [StrictAnti]]
          exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
            MeasurableSet.iInter fun _ =>
              measurableSet_lt (measurable_pi_apply j : Measurable (fun w : Y => w j))
                (measurable_pi_apply i)
        have pos : MeasurableSet {w : Y | 0<w (Fin.last n)} :=
          measurableSet_lt measurable_const (measurable_pi_apply _)
        have G : MeasurableSet {w : Y | StrictAnti w ∧ 0<w (Fin.last n)} := ant.inter pos
        exact G.preimage measurable_snd
      exact (ENNReal.measurable_ofReal.comp (by fun_prop)).ite O measurable_const
  have fm : Measurable f := hf.lintegral_prod_right'
  have e (z : ℝ×Y) : (∫⁻ w : Fin (n+1)→ℝ,
      if 0<z.1 ∧ (∀ i,0<z.2 i) then
        g (jointABTPositions (n+1) z)*jointABTOrderedRateIntegrand n z.1 z.2 w
      else 0) = A.indicator f z := by
    by_cases hz : 0<z.1 ∧ ∀ i,0<z.2 i
    · have ha : z∈A := ⟨hz.1,Set.mem_univ_pi.mpr hz.2⟩
      simp only [if_pos hz,indicator_of_mem ha,f]
    · have ha : z∉A := fun h => hz ⟨h.1,Set.mem_univ_pi.mp h.2⟩
      simp only [if_neg hz,lintegral_zero,Set.indicator_apply,if_neg ha]
  simp_rw [e]
  rw [lintegral_indicator am]
  change _ = ∫⁻ z, f z ∂(volume.prod (volume : Measure Y)).restrict A
  unfold A
  rw [← Measure.prod_restrict,lintegral_prod_symm' f fm]
  change _ = ∫⁻ y in S,(∫⁻ x in I, f (x,y)) ∂(volume : Measure Y)
  rw [show (volume : Measure Y).restrict S=
    Measure.pi (fun _ : Fin (n+1) => volume.restrict I)
    from Measure.restrict_pi_pi _ _]
  apply lintegral_congr
  intro y
  apply lintegral_congr
  intro x
  unfold f
  simp_rw [joint_abt_consecutive_volume_factor,joint_abt_selected_positions_increment_chart]
  rw [lintegral_mul_const _ (joint_abt_ordered_rate_integrand_measurable n x y),
    joint_abt_ordered_rate_integral_positive_support]
  rw [lintegral_const_mul _ (joint_abt_ordered_rate_integrand_measurable n x y)]
  exact mul_comm _ _

end
end Erdos708
