import Erdos708.JointStickActualCandidate
import Erdos708.JointFiniteSharedMarking
import Erdos708.JointStickInfiniteLimit
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace Erdos708
open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section

/-- Product of finite base densities, without identifying coordinates
or changing the location band. -/
theorem joint_finite_product_withDensity (j : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ≥0∞) (fm : Measurable f)
    [IsFiniteMeasure (μ.withDensity f)] :
    Measure.pi (fun _ : Fin j => μ.withDensity f) =
      (Measure.pi (fun _ : Fin j => μ)).withDensity (fun x => ∏ i, f (x i)) := by
  classical
  apply Measure.pi_eq (fun s hs => ?_)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  simp_rw [withDensity_apply _ (hs _),← lintegral_indicator (hs _)]
  rw [← joint_finite_lintegral_product j (fun _ => μ)
    (fun i => (s i).indicator f) (fun i => fm.indicator (hs i)),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  apply lintegral_congr
  intro x
  by_cases hx : x∈Set.univ.pi s
  · rw [indicator_of_mem hx]
    exact prod_congr rfl fun i _ => (indicator_of_mem (hx i (mem_univ _)) _).symm
  · rw [indicator_of_not_mem hx]
    obtain ⟨i,hi⟩ : ∃ i, x i∉s i := by
      by_contra! h
      exact hx (fun i _ => h i)
    exact (prod_eq_zero (mem_univ i) (indicator_of_not_mem hi _)).symm

/-- Pushing the base through a measurable location map commutes with
adding the mark channel pulled back along that map. -/
theorem joint_mark_compProd_push {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) [SFinite μ] (g : A → B) (gm : Measurable g)
    (κ : Kernel B C) [IsMarkovKernel κ] :
    (μ.compProd (κ.comap g gm)).map (fun p => (g p.1,p.2)) =
      (μ.map g).compProd κ := by
  have pm : Measurable (fun p : A × C => (g p.1,p.2)) :=
    (gm.comp measurable_fst).prodMk measurable_snd
  ext s hs
  rw [Measure.map_apply pm hs,Measure.compProd_apply (hs.preimage pm),Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) gm]
  apply lintegral_congr
  intro a
  rw [Kernel.comap_apply']
  rfl

theorem joint_finite_product_map (j : ℕ) {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [IsFiniteMeasure μ] (g : A → B) (gm : Measurable g) :
    (Measure.pi (fun _ : Fin j => μ)).map (fun x i => g (x i)) =
      Measure.pi (fun _ : Fin j => μ.map g) := by
  apply (Measure.pi_eq (fun s hs => ?_)).symm
  have jm : Measurable (fun x : Fin j → A => fun i => g (x i)) :=
    measurable_pi_iff.mpr (fun i => gm.comp (measurable_pi_apply i))
  rw [Measure.map_apply jm (MeasurableSet.univ_pi hs)]
  have split : (fun x : Fin j → A => fun i => g (x i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => g ⁻¹' s i) := by ext x; simp
  rw [split,Measure.pi_pi]
  exact prod_congr rfl (fun i _ => (Measure.map_apply gm (hs i)).symm)

/-- The factor on the measured band is unchanged by the ambient clamp. -/
def jointMarkClamp (c : ℝ) (cu : c≤1) (a : ℝ) : Set.Icc c 1 :=
  ⟨max c (min 1 a),le_max_left _ _,max_le cu (min_le_left _ _)⟩

theorem joint_mark_clamp_measurable (c : ℝ) (cu : c≤1) : Measurable (jointMarkClamp c cu) :=
  (measurable_const.max (measurable_const.min measurable_id)).subtype_mk

theorem joint_mark_clamp_coe (c : ℝ) (cu : c≤1) (a : Set.Icc c 1) :
    jointMarkClamp c cu (a:ℝ)=a := by
  apply Subtype.ext
  exact (by change max c (min 1 (a:ℝ))=a; rw [min_eq_right a.property.2,max_eq_right a.property.1])

/-- Ordered marked intensity at the simplex is the exact conditional
mark product over the real-coordinate location intensity. -/
theorem joint_factorial_limit_real_mark_integral (c : ℝ) (cu : c≤1)
    (j : ℕ) (ν : FiniteMeasure (JointActualRectangle c))
    (κ : Kernel (Set.Icc c 1) (Set.Icc (0:ℝ) 1)) [IsMarkovKernel κ]
    (locLaw : ν.toMeasure.map (fun p : JointActualRectangle c => (p.1:ℝ)) =
      jointActualLocationIntensity c)
    (kerLaw : ν.toMeasure.fst.compProd κ=ν.toMeasure)
    (F : (Fin j → JointActualRectangle c) → ℝ) (K : ℝ) (Kn : 0≤K)
    (fm : Measurable F) (bound : ∀ x, |F x|≤K) :
    let loc := jointMarkClamp c cu
    let B := Measure.pi (fun _ : Fin j => jointActualLocationIntensity c)
    let S := {x : Fin j → ℝ | ∑ i, (loc (x i):ℝ)<1}
    (∫ z, F z ∂(jointActualFactorialLimit c j ν).toMeasure) =
      ∫ x in S, ∫ w, F (fun i => (loc (x i),w i)) ∂Measure.pi (fun i => κ (loc (x i))) ∂B := by
  classical
  intro loc B S
  let L := Set.Icc c 1
  let W := Set.Icc (0:ℝ) 1
  let μ := jointActualLocationIntensity c
  let join (p : (Fin j → ℝ) × (Fin j → W)) := fun i => (loc (p.1 i),p.2 i)
  let pair (p : ℝ × W) := (loc p.1,p.2)
  have lm : Measurable loc := joint_mark_clamp_measurable c cu
  have pm : Measurable pair := (lm.comp measurable_fst).prodMk measurable_snd
  have jm : Measurable join := measurable_pi_iff.mpr (fun i =>
    (lm.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  have μEq : ν.toMeasure.fst.map ((↑) : L → ℝ)=μ := by
    rw [Measure.fst,Measure.map_map measurable_subtype_coe measurable_fst]
    exact locLaw
  haveI : IsFiniteMeasure μ := μEq ▸ (inferInstance : IsFiniteMeasure
    (ν.toMeasure.fst.map ((↑) : L → ℝ)))
  have fst : μ.map loc=ν.toMeasure.fst := by
    rw [← μEq,Measure.map_map lm measurable_subtype_coe]
    have eq : loc ∘ ((↑) : L → ℝ)=id := funext (joint_mark_clamp_coe c cu)
    rw [eq,Measure.map_id]
  let κ' := κ.comap loc lm
  have νEq : (μ.compProd κ').map pair=ν.toMeasure := by
    rw [joint_mark_compProd_push μ loc lm κ,fst,kerLaw]
  let C := jointFiniteMarkKernel j (fun i => κ'.comap (fun x : Fin j → ℝ => x i) (measurable_pi_apply i))
  have Cm : IsMarkovKernel C := by dsimp [C]; infer_instance
  letI : IsMarkovKernel C := Cm
  have Sm : MeasurableSet S := measurableSet_lt
    (Finset.measurable_sum _ fun i _ => measurable_subtype_coe.comp (lm.comp (measurable_pi_apply i)))
    measurable_const
  have hp : (((Measure.pi (fun _ : Fin j => μ)).restrict S).compProd C).map
      (fun p : (Fin j → ℝ) × (Fin j → W) => fun i => (p.1 i,p.2 i)) =
        (Measure.pi (fun _ : Fin j => μ.compProd κ')).restrict
          ((fun z : Fin j → ℝ×W => fun i => (z i).1) ⁻¹' S) :=
    joint_finite_mark_product_compProd_restrict j μ κ' S Sm
  let J := {z : Fin j → JointActualRectangle c | ∑ i, ((z i).1:ℝ)<1}
  have Jm : MeasurableSet J := measurableSet_lt
    (Finset.measurable_sum _ fun i _ =>
      measurable_subtype_coe.comp (measurable_fst.comp (measurable_pi_apply i))) measurable_const
  let cl (z : Fin j → ℝ×W) := fun i => pair (z i)
  have clm : Measurable cl := measurable_pi_iff.mpr (fun i => pm.comp (measurable_pi_apply i))
  have jEq : (((Measure.pi (fun _ : Fin j => μ)).restrict S).compProd C).map join =
      (jointActualFactorialLimit c j ν).toMeasure := by
    change _ = (Measure.pi (fun _ : Fin j => ν.toMeasure)).restrict J
    have comp : join = cl ∘ (fun p : (Fin j → ℝ) × (Fin j → W) => fun i => (p.1 i,p.2 i)) := rfl
    have m : Measurable (fun p : (Fin j → ℝ) × (Fin j → W) => fun i => (p.1 i,p.2 i)) :=
      measurable_pi_iff.mpr (fun i =>
        ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
    have seq : (fun z : Fin j → ℝ×W => fun i => (z i).1) ⁻¹' S = cl ⁻¹' J := rfl
    rw [comp,← Measure.map_map clm m,hp,seq,← Measure.restrict_map clm Jm]
    change ((Measure.pi (fun _ : Fin j => μ.compProd κ')).map
      (fun z i => pair (z i))).restrict J = _
    rw [joint_finite_product_map j _ pair pm,νEq]
  let U := ((Measure.pi (fun _ : Fin j => μ)).restrict S).compProd C
  haveI : IsFiniteMeasure U := by dsimp [U]; infer_instance
  have fint : Integrable (F ∘ join) U := (integrable_const K).mono
    (fm.comp jm).aestronglyMeasurable (ae_of_all _ (fun x => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg Kn] using bound (join x)))
  rw [← jEq,integral_map jm.aemeasurable fm.aestronglyMeasurable]
  change (∫ p, (F ∘ join) p ∂U) = _
  rw [Measure.integral_compProd fint]
  apply integral_congr_ae
  filter_upwards [] with x
  have ce : C x = Measure.pi (fun i => κ (loc (x i))) := by
    rw [show C=jointFiniteMarkKernel j _ from rfl,joint_finite_mark_kernel_apply]
    rfl
  rw [ce]
  rfl

/-- Connect the exact marked stick density test to the prime-side
strict-simplex factorial-limit measure already in the repository. -/
theorem joint_marked_candidate_eq_factorial_limit (c : ℝ)
    (cp : 0<c) (cu : c≤1) (j : ℕ) (ν : FiniteMeasure (JointActualRectangle c))
    (κ : Kernel (Set.Icc c 1) (Set.Icc (0:ℝ) 1)) [IsMarkovKernel κ]
    (locLaw : ν.toMeasure.map (fun p : JointActualRectangle c => (p.1:ℝ)) =
      jointActualLocationIntensity c)
    (kerLaw : ν.toMeasure.fst.compProd κ=ν.toMeasure)
    (F : (Fin j → JointActualRectangle c) → ℝ) (K : ℝ) (Kn : 0≤K)
    (fm : Measurable F) (bound : ∀ x, |F x|≤K) :
    (∫ x, jointStickMarkedTest cu j κ F x*jointStickDensity univ 1 x) =
      ∫ z,F z ∂(jointActualFactorialLimit c j ν).toMeasure := by
  classical
  let loc := jointMarkClamp c cu
  let W := Set.Icc (0:ℝ) 1
  let μ := jointActualLocationIntensity c
  let B := Measure.pi (fun _ : Fin j => μ)
  let A := Set.Icc c 1
  let J := Set.univ.pi (fun _ : Fin j => A)
  let S := {x : Fin j → ℝ | ∑ i, (loc (x i):ℝ)<1}
  let f (z : ℝ) := ENNReal.ofReal z⁻¹
  let D (x : Fin j → ℝ) := ∏ i, f (x i)
  let M (x : Fin j → ℝ) := ∫ w : Fin j → W, F (fun i => (loc (x i),w i)) ∂Measure.pi (fun i => κ (loc (x i)))
  have μEq : ν.toMeasure.fst.map ((↑) : Set.Icc c 1 → ℝ)=μ := by
    rw [Measure.fst,Measure.map_map measurable_subtype_coe measurable_fst]
    exact locLaw
  haveI : IsFiniteMeasure μ := μEq ▸ (inferInstance : IsFiniteMeasure
    (ν.toMeasure.fst.map ((↑) : Set.Icc c 1 → ℝ)))
  haveI : IsFiniteMeasure ((volume.restrict A).withDensity f) := (inferInstance : IsFiniteMeasure μ)
  haveI : IsFiniteMeasure (volume.restrict A) := ⟨by
    simp [A,Real.volume_Icc]⟩
  have d0 : Measurable f := measurable_id.inv.ennreal_ofReal
  have dm : Measurable D :=
    Finset.measurable_prod _ fun i _ => d0.comp (measurable_pi_apply i)
  have Sm : MeasurableSet S := measurableSet_lt
    (Finset.measurable_sum _ fun i _ => measurable_subtype_coe.comp
      ((joint_mark_clamp_measurable c cu).comp (measurable_pi_apply i)))
    measurable_const
  have pEq : B = (volume.restrict J).withDensity D := by
    change (Measure.pi (fun _ : Fin j => (volume.restrict A).withDensity f))=_
    rw [joint_finite_product_withDensity j (volume.restrict A) f d0,← Measure.restrict_pi_pi]
    rfl
  rw [joint_factorial_limit_real_mark_integral c cu j ν κ locLaw kerLaw F K Kn fm bound]
  change (∫ x, jointStickMarkedTest cu j κ F x*jointStickDensity univ 1 x) = ∫ x in S,M x ∂B
  rw [pEq,restrict_withDensity Sm,Measure.restrict_restrict Sm,
    integral_withDensity_eq_integral_toReal_smul dm (ae_of_all _ (fun x =>
      lt_top_iff_ne_top.mpr (ENNReal.prod_ne_top (fun i _ => ENNReal.ofReal_ne_top)))) M,
    ← integral_indicator (Sm.inter (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc)))]
  apply integral_congr_ae
  filter_upwards [] with x
  have test : jointStickMarkedTest cu j κ F x = J.indicator M x := rfl
  rw [test]
  by_cases hx : x∈J
  · have eq (i : Fin j) : (loc (x i):ℝ)=x i := by
      exact congrArg Subtype.val (joint_mark_clamp_coe c cu
        ⟨x i, hx i (Set.mem_univ _)⟩)
    have calcD : (D x).toReal = ((∏ i,x i))⁻¹ := by
      dsimp only [D, f]
      rw [ENNReal.toReal_prod, ← Finset.prod_inv_distrib]
      exact prod_congr rfl fun i _ =>
        ENNReal.toReal_ofReal (inv_nonneg.mpr (cp.le.trans (hx i (Set.mem_univ _)).1))
    have sEq : x∈S ↔ (∑ i,x i)<1 := by
      change (∑ i,(loc (x i):ℝ))<1 ↔ _
      simp_rw [eq]
    by_cases h : (∑ i,x i)<1
    · rw [indicator_of_mem hx,indicator_of_mem (show x ∈ S ∩ J from ⟨sEq.mpr h,hx⟩),
        jointStickDensity,if_pos h,smul_eq_mul,calcD,mul_comm]
    · rw [indicator_of_mem hx,indicator_of_not_mem (fun a => h (sEq.mp a.1)),
        jointStickDensity,if_neg h,mul_zero]
  · rw [indicator_of_not_mem hx,indicator_of_not_mem (fun a => hx a.2),zero_mul]

end
end Erdos708
