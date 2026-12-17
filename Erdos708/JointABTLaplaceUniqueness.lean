import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Topology.ContinuousMap.Weierstrass

namespace Erdos708
open MeasureTheory Set Real Finset
open scoped Topology Polynomial
noncomputable section

/-- On the compact unit interval, the ordinary integer moments determine
the probability law. This is the compact step behind Laplace uniqueness
for the gamma tail in ABT Lemma 7.1. -/
theorem joint_abt_compact_moments_determine_law
    (μ ν : Measure (Icc (0:ℝ) 1)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (M : ∀ k : ℕ, (∫ x, (x:ℝ)^k ∂μ)=(∫ x, (x:ℝ)^k ∂ν)) : μ=ν := by
  let K := Icc (0:ℝ) 1
  letI : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  have int {m : Measure K} [IsFiniteMeasure m] (f : C(K,ℝ)) : Integrable f m :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have poly (p : ℝ[X]) : (∫ x : K, p.eval (x:ℝ) ∂μ)=(∫ x : K, p.eval (x:ℝ) ∂ν) := by
    simp only [Polynomial.eval_eq_sum,Polynomial.sum]
    rw [integral_finset_sum,integral_finset_sum]
    · apply sum_congr rfl
      intro k _
      rw [integral_const_mul,integral_const_mul,M]
    · intro k _
      exact int (⟨fun x : K => p.coeff k*(x:ℝ)^k,by fun_prop⟩ : C(K,ℝ))
    · intro k _
      exact int (⟨fun x : K => p.coeff k*(x:ℝ)^k,by fun_prop⟩ : C(K,ℝ))
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  apply eq_of_abs_sub_le_all
  intro ε ep
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap 0 1 f.toContinuousMap (ε/2)
    (half_pos ep)
  let q := p.toContinuousMapOn K
  have pt (x : K) : |q x-f x|≤ε/2 := by
    have le := ContinuousMap.norm_coe_le_norm (q-f.toContinuousMap) x
    exact (by simpa only [Real.norm_eq_abs,ContinuousMap.sub_apply] using le : |q x-f x|≤‖q-f.toContinuousMap‖).trans hp.le
  have err (m : Measure K) [IsProbabilityMeasure m] :
      |(∫ x, q x ∂m)-(∫ x, f x ∂m)|≤ε/2 := by
    change |(∫ x, q x ∂m)-(∫ x, f.toContinuousMap x ∂m)|≤ε/2
    rw [← integral_sub (int (m:=m) q) (int (m:=m) f.toContinuousMap)]
    refine abs_integral_le_integral_abs.trans ?_
    have j := integral_mono (int (m:=m) (q-f.toContinuousMap)).abs (integrable_const (μ:=m) (ε/2)) pt
    simpa using j
  have P : (∫ x,q x ∂μ)=(∫ x,q x ∂ν) := poly p
  have hμ := err μ
  have hν := err ν
  rw [P] at hμ
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hμ).2,(abs_le.mp hν).1],
    by linarith only [(abs_le.mp hμ).1,(abs_le.mp hν).2]⟩

/-- Integer Laplace values already determine a probability law supported
on nonnegative reals. The inverse of exp(-x) on its image is -log. -/
theorem joint_abt_nonnegative_laplace_determines_law
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (mp : ∀ᵐ x ∂μ, 0≤x) (np : ∀ᵐ x ∂ν, 0≤x)
    (M : ∀ k : ℕ, (∫ x,exp (-(k:ℝ)*x) ∂μ)=(∫ x,exp (-(k:ℝ)*x) ∂ν)) :
    μ=ν := by
  let K := Icc (0:ℝ) 1
  let xmap (x : ℝ) : K := ⟨exp (-(max x 0)),(exp_pos _).le,
    exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩
  have xm : Measurable xmap := by
    apply Measurable.subtype_mk
    fun_prop
  haveI : IsProbabilityMeasure (μ.map xmap) := isProbabilityMeasure_map xm.aemeasurable
  haveI : IsProbabilityMeasure (ν.map xmap) := isProbabilityMeasure_map xm.aemeasurable
  have powcast (x : ℝ) (xp : 0≤x) (k : ℕ) :
      (xmap x:ℝ)^k=exp (-(k:ℝ)*x) := by
    change exp (-(max x 0))^k=_
    rw [max_eq_left xp,← exp_nat_mul]
    congr 1
    ring
  have mm : μ.map xmap=ν.map xmap := by
    apply joint_abt_compact_moments_determine_law
    intro k
    have hm : StronglyMeasurable (fun x : K => (x:ℝ)^k) :=
      (continuous_subtype_val.pow k).stronglyMeasurable
    rw [integral_map xm.aemeasurable hm.aestronglyMeasurable,
      integral_map xm.aemeasurable hm.aestronglyMeasurable]
    calc
      _ = ∫ x, exp (-(k:ℝ)*x) ∂μ := by
        apply integral_congr_ae
        exact mp.mono (fun x hx => powcast x hx k)
      _ = ∫ x, exp (-(k:ℝ)*x) ∂ν := M k
      _ = _ := by
        apply integral_congr_ae
        exact np.mono (fun x hx => (powcast x hx k).symm)
  let inv (x : K) : ℝ := -log (x:ℝ)
  have mi : Measurable inv := by unfold inv; fun_prop
  have idem {m : Measure ℝ} (pos : ∀ᵐ x ∂m, 0≤x) :
      (m.map xmap).map inv=m := by
    rw [Measure.map_map mi xm]
    have eq : inv ∘ xmap =ᵐ[m] id := by
      filter_upwards [pos] with x hx
      simp [inv,xmap,Function.comp_def,log_exp,max_eq_left hx]
    rw [Measure.map_congr eq,Measure.map_id]
  exact (idem mp).symm.trans ((congrArg (Measure.map inv) mm).trans (idem np))

end
end Erdos708
