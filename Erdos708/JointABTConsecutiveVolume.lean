import Erdos708.JointABTProductDensity

namespace Erdos708
open MeasureTheory Set Real Finset Filter ProbabilityTheory
open scoped ENNReal Topology
noncomputable section

/-- After integrating the residual Poisson process, the factor b/a
cancels the rate a in the initial exponential density. -/
theorem joint_abt_consecutive_tail_kernel_density (n : ℕ)
    (g : (Fin (n+2)→ℝ)→ℝ≥0∞) (gm : Measurable g)
    (z : Fin (n+1)→ℝ×ℝ) (hz : jointABTSelectedOrdered n z) :
    jointABTConsecutiveTailKernel n g z =
      ∫⁻ x : ℝ in Ioi 0, ENNReal.ofReal ((z (Fin.last n)).1*exp (-((z 0).1*x))) *
        g (jointABTSelectedPositions n z x) := by
  let a := (z 0).1
  let b := (z (Fin.last n)).1
  have bp : 0<b := hz.2
  have ap : 0<a := bp.trans_le (hz.1.antitone (Fin.zero_le _))
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let f (x : ℝ) := ENNReal.ofReal (a*exp (-(a*x)))
  let H (x : ℝ) := g (jointABTSelectedPositions n z x)
  have HM : Measurable H := gm.comp (measurable_pi_lambda _ fun j =>
    measurable_id.add measurable_const)
  have fm : Measurable f := ENNReal.measurable_ofReal.comp (by fun_prop)
  unfold jointABTConsecutiveTailKernel
  rw [if_pos hz,jointABTRateMarkMeasure,if_pos ap]
  change ENNReal.ofReal (b/a)*(∫⁻ x,H x ∂μ.withDensity f) = _
  rw [lintegral_withDensity_eq_lintegral_mul μ fm HM]
  change ENNReal.ofReal (b/a)*(∫⁻ x,f x*H x ∂μ)=_
  rw [← lintegral_const_mul _ (fm.mul HM)]
  apply lintegral_congr
  intro x
  change ENNReal.ofReal (b/a)*(ENNReal.ofReal (a*exp (-(a*x)))*H x) =
    ENNReal.ofReal (b*exp (-(a*x)))*H x
  rw [← mul_assoc,← ENNReal.ofReal_mul (div_nonneg bp.le ap.le)]
  congr 2
  field_simp [ap.ne'] <;> ring

/-- The selected-point kernel is measurable, by measurability of the
actual rate-tail law and the parameterized Markov integral. -/
theorem joint_abt_consecutive_tail_kernel_measurable (n : ℕ)
    (g : (Fin (n+2)→ℝ)→ℝ≥0∞) (gm : Measurable g) :
    Measurable (jointABTConsecutiveTailKernel n g) := by
  let Y := Fin (n+1)→ℝ×ℝ
  have ht (i : Fin (n+1)) : Measurable (fun z : Y => (z i).1) := (measurable_pi_apply i).fst
  have mono : MeasurableSet {z : Y | jointABTSelectedOrdered n z} := by
    have e : {z : Y | jointABTSelectedOrdered n z}=
        (⋂ i : Fin (n+1), ⋂ j : Fin (n+1), ⋂ _h : i<j, {z : Y | (z j).1<(z i).1}) ∩
        {z : Y | 0<(z (Fin.last n)).1} := by ext z; simp [jointABTSelectedOrdered,StrictAnti]
    rw [e]
    exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (ht j) (ht i)).inter
        (measurableSet_lt measurable_const (ht _))
  have h : Measurable (fun q : Y×ℝ => g (jointABTSelectedPositions n q.1 q.2)) :=
    gm.comp (measurable_pi_lambda _ fun j => measurable_snd.add
      (Finset.measurable_sum _ fun i _ =>
        ((measurable_pi_apply (⟨i.val,by omega⟩ : Fin (n+1))).comp measurable_fst).snd))
  unfold jointABTConsecutiveTailKernel
  refine Measurable.ite mono ((ENNReal.measurable_ofReal.comp ((ht _).div (ht 0))).mul ?_) measurable_const
  have eq (z : Y) : jointABTRateMarkMeasure (z 0).1 =
      (jointABTRateMarkKernel.comap (fun z : Y => (z 0).1) (ht 0)) z := rfl
  simp_rw [eq]
  exact h.lintegral_kernel_prod_right' (κ:=jointABTRateMarkKernel.comap (fun z : Y => (z 0).1) (ht 0))


/-- Mecke density in positive selected rates, marks and the initial
position. This is the integrand in ABT's planar computation. -/
def jointABTConsecutiveVolumeIntegrand (n : ℕ) (g : (Fin (n+2)→ℝ)→ℝ≥0∞)
    (w y : Fin (n+1)→ℝ) (x : ℝ) : ℝ≥0∞ := by
  classical
  exact if jointABTSelectedOrdered n (fun i => (w i,y i)) then
    (∏ i : Fin (n+1), ENNReal.ofReal (exp (-(w i*y i)))) *
      (ENNReal.ofReal (w (Fin.last n)*exp (-(w 0*x)))*
        g (jointABTSelectedPositions n (fun i => (w i,y i)) x))
  else 0

/-- Split the selected planar rate and mark coordinates in the actual
ordered-Mecke test. The displayed integrals use only positive axes. -/
theorem joint_abt_consecutive_mecke_volume (n : ℕ)
    (g : (Fin (n+2)→ℝ)→ℝ≥0∞) (gm : Measurable g) :
    (∫⁻ q, abtOrderedDelete (n+1) (jointABTConsecutiveDeleteTest n g) q ∂jointABTPlanarLaw) =
      ∫⁻ w : Fin (n+1)→ℝ, (∫⁻ y : Fin (n+1)→ℝ, (∫⁻ x : ℝ in Ioi 0,
        jointABTConsecutiveVolumeIntegrand n g w y x)
        ∂Measure.pi (fun _ : Fin (n+1) => volume.restrict (Ioi (0:ℝ))))
        ∂Measure.pi (fun _ : Fin (n+1) => volume.restrict (Ioi (0:ℝ))) := by
  classical
  rw [joint_abt_consecutive_test_mecke n g gm,
    joint_abt_planar_intensity_finite_integral _
      (jointABTConsecutiveTailKernel n g) (joint_abt_consecutive_tail_kernel_measurable n g gm)]
  apply lintegral_congr
  intro w
  apply lintegral_congr
  intro y
  let z : Fin (n+1)→ℝ×ℝ := fun i => (w i,y i)
  by_cases hz : jointABTSelectedOrdered n z
  · rw [joint_abt_consecutive_tail_kernel_density n g gm z hz]
    have PosM : Measurable (fun x : ℝ => jointABTSelectedPositions n z x) :=
      measurable_pi_lambda _ (fun j => measurable_id.add measurable_const)
    have Hm : Measurable (fun x : ℝ => ENNReal.ofReal
        (w (Fin.last n)*exp (-(w 0*x)))*g (jointABTSelectedPositions n z x)) :=
      (ENNReal.measurable_ofReal.comp (by fun_prop)).mul (gm.comp PosM)
    change (∏ i : Fin (n+1),ENNReal.ofReal (exp (-(w i*y i)))) *
      (∫⁻ x in Ioi 0, ENNReal.ofReal (w (Fin.last n)*exp (-(w 0*x)))*
        g (jointABTSelectedPositions n z x)) = _
    rw [← lintegral_const_mul _ Hm]
    simp [jointABTConsecutiveVolumeIntegrand,hz,z]
  · have Z : jointABTConsecutiveTailKernel n g z=0 := by
      unfold jointABTConsecutiveTailKernel
      exact if_neg hz
    change (∏ i : Fin (n+1),ENNReal.ofReal (exp (-(w i*y i)))) *
      jointABTConsecutiveTailKernel n g z = _
    simp [jointABTConsecutiveVolumeIntegrand,Z,hz,z]



theorem joint_abt_consecutive_volume_integrand_measurable (n : ℕ)
    (g : (Fin (n+2)→ℝ)→ℝ≥0∞) (gm : Measurable g) :
    Measurable (fun p : ((Fin (n+1)→ℝ)×(Fin (n+1)→ℝ))×ℝ =>
      jointABTConsecutiveVolumeIntegrand n g p.1.1 p.1.2 p.2) := by
  let Y := Fin (n+1)→ℝ
  let P := (Y×Y)×ℝ
  have wu (i : Fin (n+1)) : Measurable (fun p : P => p.1.1 i) :=
    (measurable_pi_apply i).comp measurable_fst.fst
  have yu (i : Fin (n+1)) : Measurable (fun p : P => p.1.2 i) :=
    (measurable_pi_apply i).comp measurable_fst.snd
  have gate : MeasurableSet {p : P | jointABTSelectedOrdered n (fun i => (p.1.1 i,p.1.2 i))} := by
    have e : {p : P | jointABTSelectedOrdered n (fun i => (p.1.1 i,p.1.2 i))}=
        (⋂ i : Fin (n+1), ⋂ j : Fin (n+1), ⋂ _h : i<j,
          {p : P | p.1.1 j<p.1.1 i}) ∩ {p : P | 0<p.1.1 (Fin.last n)} := by
      ext p
      simp [jointABTSelectedOrdered,StrictAnti]
    rw [e]
    exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (wu j) (wu i)).inter
        (measurableSet_lt measurable_const (wu _))
  have pd : Measurable (fun p : P => ∏ i : Fin (n+1),
      ENNReal.ofReal (exp (-(p.1.1 i*p.1.2 i)))) :=
    Finset.measurable_prod _ fun i _ =>
      ENNReal.measurable_ofReal.comp (continuous_exp.measurable.comp ((wu i).mul (yu i)).neg)
  have last : Measurable (fun p : P => ENNReal.ofReal
      (p.1.1 (Fin.last n)*exp (-(p.1.1 0*p.2)))) :=
    ENNReal.measurable_ofReal.comp ((wu _).mul
      (continuous_exp.measurable.comp ((wu 0).mul measurable_snd).neg))
  have pos : Measurable (fun p : P =>
      jointABTSelectedPositions n (fun i => (p.1.1 i,p.1.2 i)) p.2) :=
    measurable_pi_lambda _ fun j => measurable_snd.add (Finset.measurable_sum _ fun i _ => yu _)
  exact (pd.mul (last.mul (gm.comp pos))).ite gate measurable_const

/-- The selected-rate integration can be moved to the innermost
position, with no integrability assumption on the nonnegative test. -/
theorem joint_abt_consecutive_mecke_integrate_rates_last (n : ℕ)
    (g : (Fin (n+2)→ℝ)→ℝ≥0∞) (gm : Measurable g) :
    (∫⁻ q, abtOrderedDelete (n+1) (jointABTConsecutiveDeleteTest n g) q ∂jointABTPlanarLaw) =
      ∫⁻ y : Fin (n+1)→ℝ, (∫⁻ x : ℝ in Ioi 0, (∫⁻ w : Fin (n+1)→ℝ,
        jointABTConsecutiveVolumeIntegrand n g w y x
        ∂Measure.pi (fun _ : Fin (n+1) => volume.restrict (Ioi (0:ℝ)))))
        ∂Measure.pi (fun _ : Fin (n+1) => volume.restrict (Ioi (0:ℝ))) := by
  rw [joint_abt_consecutive_mecke_volume n g gm]
  let Y := Fin (n+1)→ℝ
  let G := jointABTConsecutiveVolumeIntegrand n g
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let ν : Measure Y := Measure.pi (fun _ : Fin (n+1) => μ)
  have gm' : Measurable (fun p : (Y×Y)×ℝ => G p.1.1 p.1.2 p.2) :=
    joint_abt_consecutive_volume_integrand_measurable n g gm
  have h : Measurable (fun p : Y×Y => ∫⁻ x,G p.1 p.2 x ∂μ) :=
    gm'.lintegral_prod_right'
  change (∫⁻ w, ∫⁻ y, ∫⁻ x, G w y x ∂μ ∂ν ∂ν) =
    ∫⁻ y, ∫⁻ x, ∫⁻ w, G w y x ∂ν ∂μ ∂ν
  rw [lintegral_lintegral_swap (f:=fun w y => ∫⁻ x,G w y x ∂μ) h.aemeasurable]
  apply lintegral_congr
  intro y
  have m : Measurable (fun p : Y×ℝ => G p.1 y p.2) :=
    gm'.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  exact lintegral_lintegral_swap (f:=fun w x => G w y x) m.aemeasurable

end
end Erdos708
