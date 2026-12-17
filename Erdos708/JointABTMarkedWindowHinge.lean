import Erdos708.ABTFinitePoissonPGF
import Erdos708.JointFiniteSharedMarking
import Erdos708.JointActualCompound
import Erdos708.JointActualFactorial
import Mathlib.Probability.Distributions.Poisson
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod

namespace Erdos708
open MeasureTheory ProbabilityTheory Set Real Finset
open scoped ENNReal
noncomputable section

/-- Sum of marks on a finite counted chart, with the original count. -/
def jointABTMarkedChartLoad {K : Type*} (w : K → ℝ) (a : ABTChart K) : ℝ :=
  ∑ i, w (a.2 i)

theorem joint_abt_marked_chart_load_measurable {K : Type*} [MeasurableSpace K]
    (w : K → ℝ) (wm : Measurable w) : Measurable (jointABTMarkedChartLoad w) := by
  intro s sm
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  exact (Finset.measurable_sum (univ : Finset (Fin n)) (fun i _ =>
    wm.comp (measurable_pi_apply i))) sm

/-- Scalar factor from the unnormalized intensity product. -/
theorem joint_abt_pi_rate_smul {K : Type*} [MeasurableSpace K]
    (r : NNReal) (p : Measure K) [IsProbabilityMeasure p] (n : ℕ) :
    Measure.pi (fun _ : Fin n => (r:ENNReal) • p) =
      (r:ENNReal)^n • Measure.pi (fun _ : Fin n => p) := by
  letI : IsFiniteMeasure ((r:ENNReal) • p) := ⟨by rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]; exact ENNReal.coe_lt_top⟩
  apply Measure.pi_eq
  intro s sm
  rw [Measure.smul_apply,Measure.pi_pi]
  simp only [Measure.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]

/-- The different normalization between a rate-counted ABT point chart
and the finite-intensity compound Poisson law cancels at each layer. -/
theorem joint_abt_marked_poisson_layer {K : Type*} [MeasurableSpace K]
    (r : NNReal) (p : Measure K) [IsProbabilityMeasure p]
    (ν : FiniteMeasure K) (hn : (ν:Measure K)=(r:ENNReal) • p)
    (w : K → ℝ) (n : ℕ) :
    poissonMeasure r {n} •
      (Measure.pi (fun _ : Fin n => p)).map (fun a => ∑ i, w (a i)) =
      jointMarkedPoissonPart ν w n := by
  have mass : (ν:Measure K).real Set.univ = (r:ℝ) := by
    rw [Measure.real,hn,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one,ENNReal.coe_toReal]
  unfold jointMarkedPoissonPart
  rw [mass,hn,joint_abt_pi_rate_smul,Measure.map_smul,smul_smul]
  congr 1
  simp only [poissonMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change ENNReal.ofReal (poissonPMFReal r n) =
    ENNReal.ofReal (exp (-(r:ℝ))/(n.factorial:ℝ)) * (r:ENNReal)^n
  rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_pow r.coe_nonneg,
    ← ENNReal.ofReal_mul (show 0≤exp (-(r:ℝ))/(n.factorial:ℝ) by positivity)]
  congr 1
  unfold poissonPMFReal
  ring

/-- An exact counted Poisson window chart has exactly the compound
Poisson law for the total of its marks. -/
theorem joint_abt_finite_poisson_chart_load {K : Type*} [MeasurableSpace K]
    (r : NNReal) (p : Measure K) [IsProbabilityMeasure p]
    (ν : FiniteMeasure K) (hn : (ν:Measure K)=(r:ENNReal) • p)
    (w : K → ℝ) (wm : Measurable w) :
    (abtFinitePoissonChart r p).map (jointABTMarkedChartLoad w) =
      jointMarkedPoissonLoad ν w := by
  rw [abtFinitePoissonChart, Measure.map_sum (joint_abt_marked_chart_load_measurable w wm).aemeasurable,
    jointMarkedPoissonLoad]
  congr 1
  funext n
  rw [Measure.map_smul,Measure.map_map (joint_abt_marked_chart_load_measurable w wm)
    (abt_chart_mk_measurable n)]
  exact joint_abt_marked_poisson_layer r p ν hn w n

/-- Count-by-count marking of a finite Poisson point-window chart.
Within a stratum the same kernel is sampled independently at each
location. The chart referred to here is the counted finite point chart,
not a Poisson assumption on the full spacing process. -/
def jointABTMarkedWindow {L B : Type*}
    [MeasurableSpace L] [MeasurableSpace B] [Nonempty B]
    (r : NNReal) (p : Measure L) (κ : Kernel L B) : Measure (ABTChart (L × B)) :=
  Measure.sum (fun n : ℕ =>
    let K := jointFiniteMarkKernel n (fun i => κ.comap (fun x : Fin n → L => x i) (measurable_pi_apply i))
    let join := fun a : (Fin n → L) × (Fin n → B) => fun i => (a.1 i,a.2 i)
    poissonMeasure r {n} •
      (((Measure.pi (fun _ : Fin n => p)).compProd K).map join).map
        (Sigma.mk (β := fun n : ℕ => Fin n → (L × B)) n))

/-- Conditional marking of a chart with the exact finite Poisson point law
gives the exact finite Poisson chart of marked points. -/
theorem joint_abt_marked_window_chart {L B : Type*}
    [MeasurableSpace L] [MeasurableSpace B] [Nonempty B]
    (r : NNReal) (p : Measure L) [IsProbabilityMeasure p]
    (κ : Kernel L B) [IsMarkovKernel κ] :
    jointABTMarkedWindow r p κ = abtFinitePoissonChart r (p.compProd κ) := by
  unfold jointABTMarkedWindow abtFinitePoissonChart
  congr 1
  funext n
  dsimp only
  rw [joint_finite_mark_product_compProd n p κ]

/-- The exact independent marginal needed by the common-gap argument.
A separate theorem must still identify the positive gap chart and its
conditional mark law with these counted strata. -/
theorem joint_abt_marked_window_hinge {L B : Type*}
    [MeasurableSpace L] [MeasurableSpace B] [Nonempty B]
    (ρ : Measure (ABTChart (L × B)))
    (r : NNReal) (p : Measure L) [IsProbabilityMeasure p]
    (κ : Kernel L B) [IsMarkovKernel κ]
    (ν : FiniteMeasure (L × B)) (hn : (ν:Measure (L×B))=(r:ENNReal) • (p.compProd κ))
    (chart : ρ = jointABTMarkedWindow r p κ)
    (w : L × B → ℝ) (wm : Measurable w)
    (wp : ∀ z, 0 ≤ w z ∧ w z ≤ 1) (d : ℝ) (dp : 0 ≤ d) :
    (∫ a, max (jointABTMarkedChartLoad w a-d) 0 ∂ρ) = jointMarkedPoissonHinge ν w d := by
  have load : ρ.map (jointABTMarkedChartLoad w) = jointMarkedPoissonLoad ν w := by
    rw [chart,joint_abt_marked_window_chart]
    exact joint_abt_finite_poisson_chart_load r (p.compProd κ) ν hn w wm
  calc
    _ = ∫ y, max (y-d) 0 ∂ρ.map (jointABTMarkedChartLoad w) :=
      (integral_map (joint_abt_marked_chart_load_measurable w wm).aemeasurable
        (by fun_prop : Continuous (fun y : ℝ => max (y-d) 0)).aestronglyMeasurable).symm
    _ = _ := load ▸ joint_marked_poisson_hinge_eq ν w wm wp d dp

/-- The band has the exact scale-invariant, finite, positive rate. -/
theorem joint_abt_location_rate (c : ℝ) (cp : 0 < c) (cu : c < 1) :
    jointActualLocationIntensity c Set.univ = ENNReal.ofReal (log (1/c)) := by
  have int : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Icc c 1) :=
    (continuousOn_id.inv₀ (fun x hx => (cp.trans_le hx.1).ne')).integrableOn_Icc
  have nonneg : 0 ≤ᵐ[volume.restrict (Set.Icc c 1)] (fun x : ℝ => x⁻¹) :=
    (ae_restrict_mem measurableSet_Icc).mono (fun x hx => inv_nonneg.mpr (cp.le.trans hx.1))
  rw [jointActualLocationIntensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal int nonneg,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le cu.le,integral_inv_of_pos cp zero_lt_one]

/-- Normalize the actual marked disintegration with the Poisson rate
log(1/c). The same unmarked probability also has exactly the normalized
scale-invariant location marginal. -/
theorem joint_abt_normalized_mark_disintegration (c : ℝ) (cp : 0 < c) (cu : c < 1)
    (ν : FiniteMeasure (JointActualRectangle c))
    (proj : ν.toMeasure.map (fun z : JointActualRectangle c => (z.1:ℝ)) =
      jointActualLocationIntensity c)
    (κ : Kernel (Set.Icc c 1) (Set.Icc (0:ℝ) 1)) [IsMarkovKernel κ]
    (ker : ν.toMeasure.fst.compProd κ = ν.toMeasure) :
    let r : NNReal := ⟨log (1/c), (log_pos ((one_lt_div cp).mpr (by simpa using cu))).le⟩
    let p : Measure (Set.Icc c 1) := (r:ENNReal)⁻¹ • ν.toMeasure.fst
    IsProbabilityMeasure p ∧ (ν:Measure (JointActualRectangle c))=(r:ENNReal)•(p.compProd κ) ∧
      p.map (fun x : Set.Icc c 1 => (x:ℝ)) =
        (r:ENNReal)⁻¹ • jointActualLocationIntensity c := by
  intro r p
  have r0' : 0<log (1/c) := log_pos ((one_lt_div cp).mpr (by simpa using cu))
  have rp : (0:ENNReal)<r := by exact_mod_cast r0'
  have r0 : (r:ENNReal)≠0 := rp.ne'
  have rt : (r:ENNReal)≠⊤ := ENNReal.coe_ne_top
  have real : (r:ENNReal) = ENNReal.ofReal (log (1/c)) := by exact ENNReal.ofReal_coe_nnreal.symm
  have mm : Measurable (fun z : JointActualRectangle c => (z.1:ℝ)) :=
    measurable_subtype_coe.comp measurable_fst
  have mass : ν.toMeasure Set.univ = (r:ENNReal) := by
    calc
      _ = ν.toMeasure.map (fun z : JointActualRectangle c => (z.1:ℝ)) Set.univ :=
        by rw [Measure.map_apply mm MeasurableSet.univ,Set.preimage_univ]
      _ = _ := by rw [proj,joint_abt_location_rate c cp cu,← real]
  have pP : IsProbabilityMeasure p := by
    refine ⟨?_⟩
    change ((r:ENNReal)⁻¹ • ν.toMeasure.fst) Set.univ=1
    rw [Measure.smul_apply,smul_eq_mul,Measure.fst_univ,mass,ENNReal.inv_mul_cancel r0 rt]
  refine ⟨pP,?_,?_⟩
  · change ν.toMeasure = (r:ENNReal) • (((r:ENNReal)⁻¹ • ν.toMeasure.fst).compProd κ)
    rw [Measure.compProd_smul_left,smul_smul,ENNReal.mul_inv_cancel r0 rt,one_smul,ker]
  · change (((r:ENNReal)⁻¹ • ν.toMeasure.fst).map (fun x : Set.Icc c 1 => (x:ℝ))) = _
    rw [Measure.map_smul,Measure.fst,Measure.map_map measurable_subtype_coe measurable_fst]
    change (r:ENNReal)⁻¹ • ν.toMeasure.map (fun z : JointActualRectangle c => (z.1:ℝ)) = _
    rw [proj]

/-- The actual price mark in the Section 3 coupling has the compound
Poisson expectation once the counted positive-gap window is identified. -/
theorem joint_abt_actual_marked_window_hinge (c : ℝ) (cp : 0 < c) (cu : c < 1)
    (ν : FiniteMeasure (JointActualRectangle c))
    (proj : ν.toMeasure.map (fun z : JointActualRectangle c => (z.1:ℝ)) =
      jointActualLocationIntensity c)
    (κ : Kernel (Set.Icc c 1) (Set.Icc (0:ℝ) 1)) [IsMarkovKernel κ]
    (ker : ν.toMeasure.fst.compProd κ = ν.toMeasure)
    (ρ : Measure (ABTChart (JointActualRectangle c)))
    (d : ℝ) (dp : 0 ≤ d) :
    let r : NNReal := ⟨log (1/c), (log_pos ((one_lt_div cp).mpr (by simpa using cu))).le⟩
    let p : Measure (Set.Icc c 1) := (r:ENNReal)⁻¹ • ν.toMeasure.fst
    ρ = jointABTMarkedWindow r p κ →
    (∫ a, max (jointABTMarkedChartLoad (fun z : JointActualRectangle c => (z.2:ℝ)) a-d) 0 ∂ρ) =
      jointMarkedPoissonHinge ν (fun z : JointActualRectangle c => (z.2:ℝ)) d := by
  intro r p chart
  have data := joint_abt_normalized_mark_disintegration c cp cu ν proj κ ker
  letI : IsProbabilityMeasure p := data.1
  exact joint_abt_marked_window_hinge ρ r p κ ν data.2.1 chart
    (fun z => z.2.val) (measurable_subtype_coe.comp measurable_snd)
    (fun z => z.2.property) d dp

/-- Independently sampled conditional marks give the same total-price law
after any re-enumeration of the unmarked window. -/
theorem joint_abt_marked_tuple_load_perm {L B : Type*}
    [MeasurableSpace L] [MeasurableSpace B] (κ : Kernel L B) [IsMarkovKernel κ]
    (w : L × B → ℝ) (wm : Measurable w) (n : ℕ) (x : Fin n → L)
    (e : Equiv.Perm (Fin n)) :
    (Measure.pi (fun i => κ (x (e i)))).map
      (fun a => ∑ i, w (x (e i),a i)) =
    (Measure.pi (fun i => κ (x i))).map (fun a => ∑ i, w (x i,a i)) := by
  let f (a : Fin n → B) : ℝ := ∑ i, w (x (e i),a i)
  have fm : Measurable f := Finset.measurable_sum _ fun i _ =>
    wm.comp (measurable_const.prodMk (measurable_pi_apply i))
  have em : Measurable (fun a : Fin n → B => fun i : Fin n => a (e i)) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply (e i))
  have pr := joint_finite_mark_injective_marginal (fun i : Fin n => κ (x i)) e e.injective
  change (Measure.pi (fun i => κ (x (e i)))).map f = _
  rw [← pr,Measure.map_map fm em]
  congr 1
  funext a
  exact Equiv.sum_comp e (fun i => w (x i,a i))

end
end Erdos708
