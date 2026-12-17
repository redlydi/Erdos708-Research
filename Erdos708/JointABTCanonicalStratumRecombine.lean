import Erdos708.JointStickActualCandidate
import Erdos708.JointUniformAssembly

namespace Erdos708
open Finset MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section

/-- The arithmetic canonical hinge is the fixed finite sum of its
marked factorial expectations on the full stick law. This combines
the almost-sure conditional chart readouts without interchanging an
unbounded factorial order with integration. -/
theorem joint_abt_canonical_strata_source_hinge
    {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Countable ι]
    {B : ι → Type*} [∀ i, MeasurableSpace (B i)]
    (μ : Measure Ω) (μs : ι → Measure Ω) [∀ i, SFinite (μs i)]
    (mass : Measure.sum μs = μ)
    (κs : ∀ i, Kernel Ω (B i)) [∀ i, IsSFiniteKernel (κs i)]
    (H : ∀ i, Ω × B i → ℝ)
    (Hi : ∀ i, Integrable (H i) ((μs i).compProd (κs i)))
    {c : ℝ} (cp : 0<c) (cu : c≤1) (d : ℝ)
    (κ : Kernel (Icc c 1) (Icc (0:ℝ) 1)) [IsMarkovKernel κ]
    (ν : FiniteMeasure (JointActualRectangle c))
    (u : Ω → ℕ → ℝ) (um : Measurable u) (iid : μ.map u=jointStickInfiniteLaw)
    (readout : ∀ i, ∀ᵐ a ∂μs i,
      (∫ b, H i (a,b) ∂κs i a) = ∑ j ∈ range (⌊1/c⌋₊+1),
        jointStickInfiniteTest j 1 (u a) (jointStickMarkedTest cu j κ (jointActualDeltaPrice c j d)) /
          (j.factorial:ℝ))
    (moment : ∀ j ≤ ⌊1/c⌋₊, jointStickExpectation j 1
        (jointStickMarkedTest cu j κ (jointActualDeltaPrice c j d)) =
        ∫ z, jointActualDeltaPrice c j d z ∂(jointActualFactorialLimit c j ν).toMeasure) :
    (∑' i, ∫ a, H i a ∂(μs i).compProd (κs i)) = jointActualSourceHingeLimit c ν d := by
  let G (j : ℕ) (v : ℕ → ℝ) :=
    jointStickInfiniteTest j 1 v (jointStickMarkedTest cu j κ (jointActualDeltaPrice c j d))
  let Φ (a : Ω) := ∑ j ∈ range (⌊1/c⌋₊+1), G j (u a)/(j.factorial:ℝ)
  have Gi (j : ℕ) : Integrable (G j) jointStickInfiniteLaw := by
    let F := jointActualDeltaPrice c j d
    obtain ⟨fm,fs,fb⟩ := joint_stick_marked_test_properties cu j κ F ‖F‖ (norm_nonneg _)
      F.continuous.measurable (fun x => by simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm x)
    exact joint_stick_infinite_test_integrable_param jointStickInfiniteLaw
      j 1 c ‖F‖ (fun _ => 1) id (fun a => jointStickMarkedTest cu j κ F a.2) cp
      (norm_nonneg _) measurable_const measurable_id (fm.comp measurable_snd)
      (ae_of_all _ (fun _ => ⟨zero_le_one,le_rfl⟩)) joint_stick_infinite_ae_uniform
      (fun _ => fs) (fun _ => fb)
  have Giu (j : ℕ) : Integrable (fun a => G j (u a)) μ := by
    have H := Gi j
    rw [← iid] at H
    exact H.comp_aemeasurable um.aemeasurable
  have Φi : Integrable Φ μ := integrable_finset_sum _ (fun j _ => (Giu j).div_const _)
  have R (i : ι) :
      (∫ a, H i a ∂(μs i).compProd (κs i)) = ∫ a, Φ a ∂μs i := by
    rw [Measure.integral_compProd (Hi i)]
    exact integral_congr_ae (readout i)
  calc
    _ = ∑' i, ∫ a, Φ a ∂μs i := tsum_congr R
    _ = ∫ a, Φ a ∂μ := by
      conv_rhs => rw [← mass]
      exact (integral_sum_measure (by rwa [mass])).symm
    _ = _ := by
      unfold Φ jointActualSourceHingeLimit
      rw [integral_finset_sum _ (fun j _ => (Giu j).div_const _)]
      apply sum_congr rfl
      intro j hj
      rw [integral_div]
      congr 1
      have hg := (Gi j).aestronglyMeasurable
      rw [← iid] at hg
      rw [← integral_map um.aemeasurable hg, iid]
      exact moment j (Nat.le_of_lt_succ (mem_range.mp hj))

end
end Erdos708
