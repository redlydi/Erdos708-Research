import Erdos708.JointABTPlanarScalar
import Erdos708.JointABTCanonicalStratumRecombine

namespace Erdos708
open Finset MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal
noncomputable section

/-- Fixed type of all the mark slots used by one actual planar stratum. -/
abbrev JointABTPlanarMarks (s : JointABTSharedStratum) :=
  Fin ((jointABTPlanarBandLabels s).card+1) → Icc (0:ℝ) 1

def jointABTPlanarStratumMarkKernel {c : ℝ} (cu : c≤1)
    (κ : Kernel (Icc c 1) (Icc (0:ℝ) 1)) (s : JointABTSharedStratum) :
    Kernel JointABTPlanarConfiguration (JointABTPlanarMarks s) :=
  jointFiniteMarkKernel ((jointABTPlanarBandLabels s).card+1)
    (fun j => κ.comap (jointABTPlanarSlotLocation c cu s j)
      (joint_abt_planar_slot_location_measurable c cu s j))

instance {c : ℝ} (cu : c≤1) (κ : Kernel (Icc c 1) (Icc (0:ℝ) 1))
    [IsMarkovKernel κ] (s : JointABTSharedStratum) :
    IsMarkovKernel (jointABTPlanarStratumMarkKernel cu κ s) := by
  unfold jointABTPlanarStratumMarkKernel
  infer_instance

def jointABTPlanarCanonicalHinge (c d : ℝ) (s : JointABTSharedStratum)
    (a : JointABTPlanarConfiguration × JointABTPlanarMarks s) : ℝ :=
  max ((∑ j ∈ jointABTPlanarCommonSlots s, (a.2 j:ℝ)) +
    (if 1-jointABTPlanarX s.2.2 a.1∈Icc c 1 then (a.2 (Fin.last _):ℝ) else 0)-d-1) 0

theorem joint_abt_planar_canonical_hinge_integrable {c : ℝ} (cu : c≤1) (d : ℝ) (dp : 0≤d)
    (κ : Kernel (Icc c 1) (Icc (0:ℝ) 1)) [IsMarkovKernel κ] (s : JointABTSharedStratum) :
    Integrable (jointABTPlanarCanonicalHinge c d s)
      ((jointABTPlanarStratumLaw c s).compProd (jointABTPlanarStratumMarkKernel cu κ s)) := by
  classical
  let μ := jointABTPlanarStratumLaw c s
  let k := jointABTPlanarStratumMarkKernel cu κ s
  letI : IsFiniteMeasure μ := by unfold μ jointABTPlanarStratumLaw; infer_instance
  letI : IsMarkovKernel k := inferInstanceAs (IsMarkovKernel (jointABTPlanarStratumMarkKernel cu κ s))
  let price (j : Fin ((jointABTPlanarBandLabels s).card+1))
      (a : JointABTPlanarConfiguration × JointABTPlanarMarks s) := (a.2 j : ℝ)
  let A : Set (JointABTPlanarConfiguration × JointABTPlanarMarks s) :=
    {a | 1-jointABTPlanarX s.2.2 a.1∈Icc c 1}
  have pm (j) : Measurable (price j) := measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_snd)
  have am : MeasurableSet A := measurableSet_Icc.preimage
    (measurable_const.sub ((joint_abt_planar_X_measurable s.2.2).comp measurable_fst))
  have cm : Measurable (fun a => ∑ j ∈ jointABTPlanarCommonSlots s, price j a) :=
    Finset.measurable_sum _ (fun j _ => pm j)
  have jm : Measurable (fun a => if a∈A then price (Fin.last _) a else 0) :=
    Measurable.ite am (pm _) measurable_const
  have hm : Measurable (jointABTPlanarCanonicalHinge c d s) :=
    (((cm.add jm).sub measurable_const).sub measurable_const).max measurable_const
  change Integrable _ (μ.compProd k)
  apply (integrable_const ((jointABTPlanarCommonSlots s).card : ℝ)).mono'
    hm.aestronglyMeasurable
  filter_upwards [] with a
  rw [jointABTPlanarCanonicalHinge,Real.norm_of_nonneg (le_max_right _ _)]
  have sum_le : (∑ j ∈ jointABTPlanarCommonSlots s, (a.2 j:ℝ)) ≤
      ((jointABTPlanarCommonSlots s).card:ℝ) := by
    simpa using sum_le_sum (s := jointABTPlanarCommonSlots s)
      (fun j _ => (a.2 j).property.2)
  have end_le : (if 1-jointABTPlanarX s.2.2 a.1∈Icc c 1
      then (a.2 (Fin.last _):ℝ) else 0)≤1 := by
    split_ifs
    · exact (a.2 _).property.2
    · exact zero_le_one
  exact max_le (by linarith) (Nat.cast_nonneg _)

/-- Both axes use one actual marked configuration. The three remaining
readouts are supplied by the actual Poisson band law, actual stick
ratios, and the original marked factorial formula. -/
theorem joint_abt_planar_coupling_reduce (c : ℝ) (cp : 0<c) (cu : c<1)
    (ν : FiniteMeasure (JointActualRectangle c))
    (proj : ν.toMeasure.map (fun x : JointActualRectangle c => (x.1:ℝ)) =
      jointActualLocationIntensity c)
    (κ : Kernel (Icc c 1) (Icc (0:ℝ) 1)) [IsMarkovKernel κ]
    (ker : ν.toMeasure.fst.compProd κ=ν.toMeasure)
    (good : ∀ᵐ q ∂jointABTPlanarLaw,
      {i : ℤ | jointABTPlanarGap i q ∈ Icc c 1}.Finite ∧ ∃! k : ℤ, jointABTCutEvent k q)
    (d : ℝ) (dp : 0≤d)
    (agree :
      let r : NNReal := ⟨log (1/c), (log_pos ((one_lt_div cp).mpr (by simpa using cu))).le⟩
      let p : Measure (Icc c 1) := (r:ENNReal)⁻¹ • ν.toMeasure.fst
      ∀ g : ABTChart (Icc c 1) → ENNReal, Measurable g →
      (∀ (k : ℕ) (x : Fin k → Icc c 1) (e : Equiv.Perm (Fin k)), g ⟨k,x ∘ e⟩=g ⟨k,x⟩) →
      (∑' s : JointABTSharedStratum, ∫⁻ q, g ⟨(jointABTPlanarBandLabels s).card,
        fun j => jointABTPlanarSlotLocation c cu.le s j.castSucc q⟩ ∂jointABTPlanarStratumLaw c s) =
        ∫⁻ x, g x ∂abtFinitePoissonChart r p)
    (u : JointABTPlanarConfiguration → ℕ → ℝ) (um : Measurable u)
    (iid : jointABTPlanarLaw.map u=jointStickInfiniteLaw)
    (readout : ∀ s, ∀ᵐ a ∂jointABTPlanarStratumLaw c s,
      (∫ b, jointABTPlanarCanonicalHinge c d s (a,b) ∂jointABTPlanarStratumMarkKernel cu.le κ s a) =
      ∑ j ∈ range (⌊1/c⌋₊+1),
        jointStickInfiniteTest j 1 (u a) (jointStickMarkedTest cu.le j κ (jointActualDeltaPrice c j d)) /
          (j.factorial:ℝ))
    (moment : ∀ j ≤ ⌊1/c⌋₊, jointStickExpectation j 1
        (jointStickMarkedTest cu.le j κ (jointActualDeltaPrice c j d)) =
        ∫ z, jointActualDeltaPrice c j d z ∂(jointActualFactorialLimit c j ν).toMeasure) :
    ∃ (ρ : Measure (ℝ × ℝ × ℝ)), IsProbabilityMeasure ρ ∧
      (∀ᵐ a ∂ρ, 0 ≤ a.2.1 ∧ a.2.2 ≤ 1) ∧
      Integrable (fun a => max (a.1+a.2.2-d-1) 0) ρ ∧
      Integrable (fun a => max (a.1+a.2.1-d) 0) ρ ∧
      jointActualSourceHingeLimit c ν d = (∫ a, max (a.1+a.2.2-d-1) 0 ∂ρ) ∧
      jointMarkedPoissonHinge ν (fun z => (z.2:ℝ)) d =
        (∫ a, max (a.1+a.2.1-d) 0 ∂ρ) := by
  classical
  letI (s : JointABTSharedStratum) : SFinite (jointABTPlanarStratumLaw c s) := by
    unfold jointABTPlanarStratumLaw
    infer_instance
  obtain ⟨prob,bds,low,hi,iEq,cEq⟩ := joint_abt_planar_scalar_witness c cp cu ν proj κ ker good d dp agree
  refine ⟨jointABTPlanarScalarLaw c cu.le κ,prob,bds,low,hi,?_,iEq.symm⟩
  rw [cEq]
  exact (joint_abt_canonical_strata_source_hinge jointABTPlanarLaw (jointABTPlanarStratumLaw c)
    (joint_abt_planar_stratum_partition c good).1 (jointABTPlanarStratumMarkKernel cu.le κ)
    (jointABTPlanarCanonicalHinge c d) (joint_abt_planar_canonical_hinge_integrable cu.le d dp κ)
    cp cu.le d κ ν u um iid readout moment).symm

end
end Erdos708
