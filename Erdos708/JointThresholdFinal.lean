import Erdos708.JointABTPlanarCanonicalReadout
import Erdos708.JointABTPlanarCompactAgree
import Erdos708.JointABTMarkedFactorialBridge
import Erdos708.JointABTPlanarStickRatios

namespace Erdos708
open MeasureTheory ProbabilityTheory Finset Filter Real Set
open scoped ENNReal Topology
noncomputable section

/-- The arithmetic canonical factorial limit is the exact marked stick
factorial integral for every order, not a sampled approximation. -/
theorem joint_abt_canonical_factorial_moment (c : ℝ) (cp : 0<c) (cu : c≤1)
    (j : ℕ) (d : ℝ) (ν : FiniteMeasure (JointActualRectangle c))
    (proj : ν.toMeasure.map (fun x : JointActualRectangle c => (x.1:ℝ)) =
      jointActualLocationIntensity c)
    (κ : Kernel (Icc c 1) (Icc (0:ℝ) 1)) [IsMarkovKernel κ]
    (ker : ν.toMeasure.fst.compProd κ=ν.toMeasure) :
    jointStickExpectation j 1 (jointStickMarkedTest cu j κ (jointActualDeltaPrice c j d)) =
      ∫ z, jointActualDeltaPrice c j d z ∂(jointActualFactorialLimit c j ν).toMeasure := by
  let F := jointActualDeltaPrice c j d
  have B (z) : |F z|≤‖F‖ := by simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm z
  exact (joint_stick_actual_candidate_marked cp cu j κ F ‖F‖ (norm_nonneg _)
    F.continuous.measurable B).trans
    (joint_marked_candidate_eq_factorial_limit c cp cu j ν κ proj ker F ‖F‖
      (norm_nonneg _) F.continuous.measurable B)

/-- The original shared-mark construction on the actual planar Poisson
process yields both arithmetic limit functionals on the same law. -/
theorem joint_actual_spacing_coupling (c : ℝ) (cp : 0<c) (cu : c<1) :
    JointActualSpacingCoupling c := by
  intro ν proj κ markov ker d hd
  letI : IsMarkovKernel κ := markov
  exact joint_abt_planar_coupling_reduce c cp cu ν proj κ ker
    (joint_abt_ae_planar_shared_good c cp cu.le) d hd.1
    (joint_abt_planar_stratum_compact_agree_actual c cp cu ν proj κ ker)
    jointABTPlanarStickRatios joint_abt_planar_stick_ratios_measurable
    joint_abt_planar_stick_ratios_iid
    (joint_abt_planar_readout_of_cut_path cp cu.le d κ jointABTPlanarStickRatios
      (fun s q hq _ => joint_abt_planar_stick_ratios_stratum
        (jointABTPlanarCommon c) (jointABTPlanarExtra c) s q hq))
    (fun j _ => joint_abt_canonical_factorial_moment c cp cu.le j d ν proj κ ker)

/-- Joint Threshold Duality, source §3 Theorem 1, in the logarithmic
parameter. The comparison is uniform over all active primes and prices. -/
theorem joint_threshold_duality (c : ℝ) (cp : 0<c) (cu : c<1) :
    ∀ ε > 0, ∀ᶠ t : ℝ in atTop, ∀ (P : Finset ℕ) (w : ℕ → ℝ) (d : ℝ),
      P ⊆ jointActualPrimeBand c 1 t →
      (∀ p∈P, 0≤w p ∧ w p≤1) → d∈Icc (0:ℝ) 1 →
      jointActualSourceHinge t P w d≤jointActualIndependentHinge P w d+ε :=
  joint_actual_uniform_comparison_of_spacing_coupling c cp cu (joint_actual_spacing_coupling c cp cu)

/-- Joint Threshold Duality, source §3 Theorem 1 in the original X
parameter with its two literal finite sums. -/
theorem joint_threshold_duality_source (c : ℝ) (cp : 0<c) (cu : c<1) :
    ∀ ε > 0, ∀ᶠ X : ℝ in atTop, ∀ (P : Finset ℕ) (w : ℕ → ℝ) (d : ℝ),
      (∀ p∈P, p.Prime ∧ X^c≤(p:ℝ) ∧ (p:ℝ)≤X) →
      (∀ p∈P, 0≤w p ∧ w p≤1) → d∈Icc (0:ℝ) 1 →
      (∑ D ∈ P.powerset.filter (fun D => D.prod id ≤ ⌊X⌋₊),
        maskDelta (fun B => max (B.sum w-d-1) 0) D / ((D.prod id:ℕ):ℝ)) ≤
      (∑ B ∈ P.powerset, jointBernoulliMass P (fun p => 1/(p:ℝ)) B *
        max (B.sum w-d) 0)+ε := by
  intro ε ep
  filter_upwards [Real.tendsto_log_atTop.eventually (joint_threshold_duality c cp cu ε ep),
    eventually_gt_atTop (0:ℝ)] with X hX hp P w d hband hprices hd
  have sub : P ⊆ jointActualPrimeBand c 1 (Real.log X) := by
    intro p pp
    apply (joint_actual_prime_band_mem c 1 (Real.log X) p).mpr
    rw [one_mul,Real.exp_log hp,mul_comm c,← Real.rpow_def_of_pos hp]
    exact hband p pp
  simpa only [jointActualSourceHinge,jointActualIndependentHinge,Real.exp_log hp]
    using hX P w d sub hprices hd

/-- The loss in the coupled limit is the expectation of the single
nonnegative function in source §3, formula (5). -/
theorem joint_threshold_duality_limit_loss (c : ℝ) (cp : 0<c) (cu : c<1)
    (ν : FiniteMeasure (JointActualRectangle c))
    (proj : ν.toMeasure.map (fun x : JointActualRectangle c => (x.1:ℝ)) =
      jointActualLocationIntensity c)
    (κ : Kernel (Icc c 1) (Icc (0:ℝ) 1)) [IsMarkovKernel κ]
    (ker : ν.toMeasure.fst.compProd κ=ν.toMeasure) (d : ℝ) (hd : d∈Icc (0:ℝ) 1) :
    ∃ (ρ : Measure (ℝ × ℝ × ℝ)), IsProbabilityMeasure ρ ∧
      (∀ᵐ a ∂ρ, 0≤min (max (a.1+a.2.1-d) 0) (1+a.2.1-a.2.2)) ∧
      Integrable (fun a => min (max (a.1+a.2.1-d) 0) (1+a.2.1-a.2.2)) ρ ∧
      jointMarkedPoissonHinge ν (fun z => (z.2:ℝ)) d-jointActualSourceHingeLimit c ν d =
        ∫ a, min (max (a.1+a.2.1-d) 0) (1+a.2.1-a.2.2) ∂ρ := by
  obtain ⟨ρ,prob,bounds,si,ii,se,ie⟩ :=
    joint_actual_spacing_coupling c cp cu ν proj κ inferInstance ker d hd
  have en : ∀ᵐ a ∂ρ, 0≤min (max (a.1+a.2.1-d) 0) (1+a.2.1-a.2.2) := by
    filter_upwards [bounds] with a ha
    exact le_min (le_max_right _ _) (by linarith only [ha.1,ha.2])
  have eq : (fun a : ℝ × ℝ × ℝ => max (a.1+a.2.1-d) 0-max (a.1+a.2.2-d-1) 0) =ᵐ[ρ]
      fun a => min (max (a.1+a.2.1-d) 0) (1+a.2.1-a.2.2) := by
    filter_upwards [bounds] with a ha
    exact joint_actual_common_gap_hinge_identity a.1 a.2.1 a.2.2 d ha.1 ha.2
  refine ⟨ρ,prob,en,(ii.sub si).congr eq,?_⟩
  rw [ie,se,← integral_sub ii si]
  exact integral_congr_ae eq

end
end Erdos708
