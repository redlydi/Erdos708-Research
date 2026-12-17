import Erdos708.JointActualFactorial
import Erdos708.JointActualCompound

namespace Erdos708
open Finset Filter Real MeasureTheory Topology
noncomputable section

/-- The arithmetic source functional in the original §3 comparison. -/
def jointActualSourceHinge (t : ℝ) (P : Finset ℕ) (w : ℕ → ℝ) (d : ℝ) : ℝ :=
  ∑ D ∈ P.powerset.filter (fun D => D.prod id ≤ ⌊exp t⌋₊),
    maskDelta (fun B => max (B.sum w-d-1) 0) D / ((D.prod id:ℕ):ℝ)

/-- The independent hinge on all masks, including infeasible masks. -/
def jointActualIndependentHinge (P : Finset ℕ) (w : ℕ → ℝ) (d : ℝ) : ℝ :=
  ∑ B ∈ P.powerset, jointBernoulliMass P (fun p => 1/(p:ℝ)) B * max (B.sum w-d) 0

/-- The canonical scalar obtained by limiting all finite inverse ranks. -/
def jointActualSourceHingeLimit (c : ℝ)
    (ν : FiniteMeasure (JointActualRectangle c)) (d : ℝ) : ℝ :=
  ∑ j ∈ range (⌊1/c⌋₊+1),
    (∫ z, jointActualDeltaPrice c j d z ∂(jointActualFactorialLimit c j ν).toMeasure) /
      (j.factorial:ℝ)

/-- §3 (5): no independence is needed between the three nonnegative
load contributions. Their shared part cancels when both hinges are active. -/
theorem joint_actual_common_gap_hinge_identity (C E J d : ℝ)
    (en : 0 ≤ E) (j1 : J ≤ 1) :
    max (C+E-d) 0 - max (C+J-d-1) 0 =
      min (max (C+E-d) 0) (1+E-J) := by
  simp only [max_def,min_def]
  split_ifs <;> linarith

/-- Integrating (5) transfers a verified joint realization to a comparison
of its two expected hinges. This lemma constructs no probabilistic law. -/
theorem joint_actual_common_gap_expected_hinge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (C E J : Ω → ℝ) (d : ℝ)
    (bounds : ∀ᵐ ω ∂μ, 0 ≤ E ω ∧ J ω ≤ 1)
    (source : Integrable (fun ω => max (C ω+J ω-d-1) 0) μ)
    (indep : Integrable (fun ω => max (C ω+E ω-d) 0) μ) :
    (∫ ω, max (C ω+J ω-d-1) 0 ∂μ) ≤
      ∫ ω, max (C ω+E ω-d) 0 ∂μ := by
  apply integral_mono_ae source indep
  filter_upwards [bounds] with ω bound
  have equ := joint_actual_common_gap_hinge_identity (C ω) (E ω) (J ω) d bound.1 bound.2
  have positive : 0 ≤ min (max (C ω+E ω-d) 0) (1+E ω-J ω) :=
    le_min (le_max_right _ _) (by linarith only [bound.1,bound.2])
  linarith only [equ,positive]

/-- §3 limit-to-uniform assembly. The hypotheses state exactly the two
outstanding analytic inputs: convergence of the independent expectation,
and the marked common-gap realization of the two limiting expectations.
In particular, this is not the final unconditional Theorem 1. -/
theorem joint_actual_uniform_comparison_of_marked_coupling (c : ℝ) (cp : 0 < c) (cu : c < 1)
    (poisson : FiniteMeasure (JointActualRectangle c) → ℝ → ℝ)
    (independent :
      ∀ (t : ℕ → ℝ) (tp : ∀ n, 0 < t n), Tendsto t atTop atTop →
      ∀ (w : ℕ → ℕ → ℝ)
        (wp : ∀ n, ∀ p ∈ jointActualPrimeBand c 1 (t n), 0 ≤ w n p ∧ w n p ≤ 1)
        (ν : FiniteMeasure (JointActualRectangle c)),
        Tendsto (fun n => jointActualMarkedIntensity c (t n) (tp n) (w n) (wp n))
          atTop (𝓝 ν) →
        ∀ (d : ℕ → ℝ) (d₀ : ℝ), 0≤d₀ → Tendsto d atTop (𝓝 d₀) →
        Tendsto (fun n => jointActualIndependentHinge (jointActualPrimeBand c 1 (t n))
          (w n) (d n)) atTop (𝓝 (poisson ν d₀)))
    (coupled : ∀ (ν : FiniteMeasure (JointActualRectangle c)),
      ν.toMeasure.map (fun z : JointActualRectangle c => (z.1:ℝ)) =
        jointActualLocationIntensity c →
      ∀ (κ : ProbabilityTheory.Kernel (Set.Icc c 1) (Set.Icc (0:ℝ) 1)),
        ProbabilityTheory.IsMarkovKernel κ → ν.toMeasure.fst.compProd κ = ν.toMeasure →
      ∀ d ∈ Set.Icc (0:ℝ) 1,
      ∃ (μ : Measure (ℝ × ℝ × ℝ)), IsProbabilityMeasure μ ∧
        (∀ᵐ a ∂μ, 0 ≤ a.2.1 ∧ a.2.2 ≤ 1) ∧
        Integrable (fun a => max (a.1+a.2.2-d-1) 0) μ ∧
        Integrable (fun a => max (a.1+a.2.1-d) 0) μ ∧
        jointActualSourceHingeLimit c ν d = (∫ a, max (a.1+a.2.2-d-1) 0 ∂μ) ∧
        poisson ν d = (∫ a, max (a.1+a.2.1-d) 0 ∂μ)) :
    ∀ ε > 0, ∀ᶠ t : ℝ in atTop, ∀ (P : Finset ℕ) (w : ℕ → ℝ) (d : ℝ),
      P ⊆ jointActualPrimeBand c 1 t →
      (∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) → d ∈ Set.Icc (0:ℝ) 1 →
      jointActualSourceHinge t P w d ≤ jointActualIndependentHinge P w d+ε := by
  classical
  intro ε ep
  by_contra ht
  have bad (n : ℕ) : ∃ t : ℝ, (n:ℝ)+1 ≤ t ∧
      ∃ (P : Finset ℕ) (w : ℕ → ℝ) (d : ℝ),
        P ⊆ jointActualPrimeBand c 1 t ∧ (∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) ∧
        d ∈ Set.Icc (0:ℝ) 1 ∧
        jointActualIndependentHinge P w d+ε < jointActualSourceHinge t P w d := by
    by_contra H
    apply ht
    refine eventually_atTop.mpr ⟨(n:ℝ)+1,?_⟩
    intro x xl P w d sub bound db
    exact le_of_not_gt (fun h => H ⟨x,xl,P,w,d,sub,bound,db,h⟩)
  choose t tl P w d sub bound db fail using bad
  have tp (n : ℕ) : 0 < t n := (by positivity : 0<(n:ℝ)+1).trans_le (tl n)
  have grow : Tendsto t atTop atTop := by
    apply tendsto_atTop.mpr
    intro x
    filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
    have le : x ≤ n := (Nat.le_ceil x).trans (by exact_mod_cast hn)
    linarith only [le,tl n]
  let w₀ (n p : ℕ) : ℝ := if p ∈ P n then w n p else 0
  have w₀p (n : ℕ) (p : ℕ) (_ : p ∈ jointActualPrimeBand c 1 (t n)) :
      0 ≤ w₀ n p ∧ w₀ n p ≤ 1 := by
    dsimp [w₀]
    split_ifs with h
    · exact bound n p h
    · norm_num
  obtain ⟨ν,φ,d₀,mono,hd,dc,conv,projection,ker,_,sourceConv⟩ :=
    joint_actual_factorial_subsequence c cp cu t tp grow w₀ w₀p d db
  have source : Tendsto (fun n => jointActualSourceHinge (t (φ n))
      (P (φ n)) (w (φ n)) (d (φ n))) atTop (𝓝 (jointActualSourceHingeLimit c ν d₀)) := by
    apply sourceConv.congr'
    exact Filter.Eventually.of_forall (fun n =>
      joint_actual_zero_mark_inverse_hinge (P (φ n)) (jointActualPrimeBand c 1 (t (φ n)))
        (sub (φ n)) (w (φ n)) (d (φ n)) ⌊exp (t (φ n))⌋₊)
  have indep : Tendsto (fun n => jointActualIndependentHinge (P (φ n)) (w (φ n)) (d (φ n)))
      atTop (𝓝 (poisson ν d₀)) := by
    apply (independent (t ∘ φ) (fun n => tp (φ n)) (grow.comp mono.tendsto_atTop)
      (w₀ ∘ φ) (fun n => w₀p (φ n)) ν conv (d ∘ φ) d₀ hd.1 dc).congr'
    exact Filter.Eventually.of_forall (fun n =>
      joint_actual_zero_mark_independent_hinge (P (φ n)) (jointActualPrimeBand c 1 (t (φ n)))
        (sub (φ n)) (w (φ n)) (fun p => 1/(p:ℝ)) (d (φ n)))
  have gap : poisson ν d₀+ε ≤ jointActualSourceHingeLimit c ν d₀ :=
    le_of_tendsto_of_tendsto (indep.add tendsto_const_nhds) source
      (Filter.Eventually.of_forall (fun n => (fail (φ n)).le))
  obtain ⟨κ,markov,kernel⟩ := ker
  obtain ⟨μ,_,bounds,si,ii,se,ie⟩ := coupled ν projection κ markov kernel d₀ hd
  have cmp := joint_actual_common_gap_expected_hinge μ Prod.fst (fun a => a.2.1)
    (fun a => a.2.2) d₀ bounds si ii
  rw [← se,← ie] at cmp
  linarith only [gap,cmp,ep]


/-- The only remaining input to the uniform arithmetic theorem: the
common-mark realization on the two gap configurations in source §3. -/
def JointActualSpacingCoupling (c : ℝ) : Prop :=
  ∀ (ν : FiniteMeasure (JointActualRectangle c)),
    ν.toMeasure.map (fun z : JointActualRectangle c => (z.1:ℝ)) =
      jointActualLocationIntensity c →
    ∀ (κ : ProbabilityTheory.Kernel (Set.Icc c 1) (Set.Icc (0:ℝ) 1)),
      ProbabilityTheory.IsMarkovKernel κ → ν.toMeasure.fst.compProd κ = ν.toMeasure →
    ∀ d ∈ Set.Icc (0:ℝ) 1,
      ∃ (μ : Measure (ℝ × ℝ × ℝ)), IsProbabilityMeasure μ ∧
        (∀ᵐ a ∂μ, 0 ≤ a.2.1 ∧ a.2.2 ≤ 1) ∧
        Integrable (fun a => max (a.1+a.2.2-d-1) 0) μ ∧
        Integrable (fun a => max (a.1+a.2.1-d) 0) μ ∧
        jointActualSourceHingeLimit c ν d = (∫ a, max (a.1+a.2.2-d-1) 0 ∂μ) ∧
        jointMarkedPoissonHinge ν (fun z => (z.2:ℝ)) d =
          (∫ a, max (a.1+a.2.1-d) 0 ∂μ)

/-- Source Theorem 1 reduced to just the original marked spacing
coupling. The independent hinge convergence is already proved. -/
theorem joint_actual_uniform_comparison_of_spacing_coupling (c : ℝ)
    (cp : 0<c) (cu : c<1) (coupled : JointActualSpacingCoupling c) :
    ∀ ε > 0, ∀ᶠ t : ℝ in atTop, ∀ (P : Finset ℕ) (w : ℕ → ℝ) (d : ℝ),
      P ⊆ jointActualPrimeBand c 1 t →
      (∀ p∈P, 0≤w p ∧ w p≤1) → d∈Set.Icc (0:ℝ) 1 →
      jointActualSourceHinge t P w d≤jointActualIndependentHinge P w d+ε := by
  refine joint_actual_uniform_comparison_of_marked_coupling c cp cu
    (fun ν d => jointMarkedPoissonHinge ν (fun z => (z.2:ℝ)) d) ?_ coupled
  exact joint_actual_independent_hinge_limit c cp cu

end
end Erdos708
