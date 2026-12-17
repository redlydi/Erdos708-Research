import Erdos708.JointABTPlanarConfiguration
namespace Erdos708
open MeasureTheory Set Real Finset
open scoped ENNReal
noncomputable section

private theorem abt_planar_chart_fst_null (k : ℤ) (x : ℝ) :
    jointABTPlanarChartMeasure k (Prod.fst ⁻¹' ({x} : Set ℝ)) = 0 := by
  have h : jointABTPlanarTail 0 (Prod.fst ⁻¹' ({x} : Set ℝ)) = 0 := by
    rw [← Measure.map_apply measurable_fst (measurableSet_singleton x),
      joint_abt_planar_full_fst]
    unfold jointABTProjectedTail
    exact withDensity_absolutelyContinuous _ _
      (Measure.restrict_le_self.trans (le_refl volume) |> Measure.absolutelyContinuous_of_le
        <| measure_singleton x)
  exact (Measure.smul_absolutelyContinuous.trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)) h

private theorem abt_planar_pair_eval {X : Type*} [MeasurableSpace X] (n : ℕ)
    (μ : Measure X) [IsProbabilityMeasure μ] (i j : Fin n) (hij : i ≠ j) :
    (Measure.pi (fun _ : Fin n => μ)).map (fun q => (q i,q j)) = μ.prod μ := by
  classical
  symm
  apply Measure.prod_eq
  intro s t hs ht
  rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (hs.prod ht)]
  let F : Fin n → Set X := Function.update (Function.update (fun _ => univ) i s) j t
  have he : (fun q : Fin n → X => (q i,q j)) ⁻¹' (s ×ˢ t) = univ.pi F := by
    ext q
    simp only [Set.mem_preimage,Set.mem_prod,Set.mem_univ_pi]
    constructor
    · rintro ⟨a,b⟩ l
      by_cases hj : l = j
      · subst l; simpa [F]
      by_cases hi : l = i
      · subst l; simpa [F,Function.update_of_ne hij]
      · simp [F,Function.update_of_ne hj,Function.update_of_ne hi]
    · intro h
      exact ⟨by simpa [F,Function.update_of_ne hij] using h i, by simpa [F] using h j⟩
  rw [he,Measure.pi_pi,← mul_prod_erase _ _ (mem_univ i)]
  have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i := mem_erase.mpr ⟨Ne.symm hij,mem_univ j⟩
  rw [← mul_prod_erase _ _ hj]
  have rest : (∏ x ∈ ((Finset.univ : Finset (Fin n)).erase i).erase j, μ (F x)) = 1 := by
    apply prod_eq_one
    intro x hx
    simp [F,Function.update_of_ne (mem_erase.mp hx).1,
      Function.update_of_ne (mem_erase.mp (mem_erase.mp hx).2).1]
  simp [rest,F,Function.update_of_ne hij]

private theorem abt_planar_iid_fst_inj (k : ℤ) (n : ℕ) :
    ∀ᵐ q ∂Measure.pi (fun _ : Fin n => jointABTPlanarChartMeasure k),
      Function.Injective (fun i => (q i).1) := by
  let μ := jointABTPlanarChartMeasure k
  let D : Set ((ℝ×ℝ)×(ℝ×ℝ)) := {p | p.1.1 ≠ p.2.1}
  have dM : MeasurableSet D := (isClosed_eq (continuous_fst.comp continuous_fst)
    (continuous_fst.comp continuous_snd)).measurableSet.compl
  have dae : ∀ᵐ p ∂μ.prod μ, p ∈ D := by
    apply (Measure.ae_prod_iff_ae_ae dM).mpr
    apply ae_of_all
    intro a
    rw [ae_iff]
    simpa only [μ, Set.preimage, Set.mem_singleton_iff, not_not, eq_comm] using abt_planar_chart_fst_null k a.1
  have each (i j : Fin n) :
      ∀ᵐ q ∂Measure.pi (fun _ : Fin n => μ), i ≠ j → (q i).1 ≠ (q j).1 := by
    by_cases h : i = j
    · exact ae_of_all _ (fun _ hh => (hh h).elim)
    have hmap := abt_planar_pair_eval n μ i j h
    have hm : Measurable (fun q : Fin n → ℝ×ℝ => (q i,q j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    rw [← hmap] at dae
    filter_upwards [(ae_map_iff hm.aemeasurable dM).mp dae] with q hq _
    exact hq
  have h := ae_all_iff.mpr (fun i => ae_all_iff.mpr (each i))
  filter_upwards [h] with q hq
  intro i j eq
  exact Classical.byContradiction (fun hn => hq i j hn eq)

private theorem abt_planar_chart_w_prop (k : ℤ)
    (P : ABTChart (ℝ×ℝ) → Prop)
    (hP : ∀ n, MeasurableSet {q : Fin n → ℝ×ℝ | P ⟨n,q⟩})
    (h : ∀ n, ∀ᵐ q ∂Measure.pi (fun _ : Fin n => jointABTPlanarChartMeasure k), P ⟨n,q⟩) :
    ∀ᵐ q ∂jointABTPlanarChartLaw k, P q := by
  have hm : MeasurableSet {q : ABTChart (ℝ×ℝ) | ¬P q} := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro n
    exact (hP n).compl
  rw [ae_iff, jointABTPlanarChartLaw, abt_finite_poisson_chart_apply _ _ _ hm]
  apply ENNReal.tsum_eq_zero.mpr
  intro n
  exact mul_eq_zero_of_right _ (ae_iff.mp (h n))

private theorem abt_planar_chart_inj_measurable (n : ℕ) :
    MeasurableSet {q : Fin n → ℝ×ℝ | Function.Injective (fun i => (q i).1)} := by
  classical
  have e : {q : Fin n → ℝ×ℝ | Function.Injective (fun i => (q i).1)} =
    ⋂ i : Fin n, ⋂ j : Fin n, {q : Fin n → ℝ×ℝ | i ≠ j → (q i).1 ≠ (q j).1} := by
    ext q
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · exact fun h i j ne eq => ne (h eq)
    · exact fun h i j eq => Classical.byContradiction (fun ne => h i j ne eq)
  rw [e]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  by_cases h : i = j
  · simp [h]
  have hc : MeasurableSet {q : Fin n → ℝ×ℝ | (q i).1 ≠ (q j).1} :=
    (isClosed_eq (continuous_fst.comp (continuous_apply i : Continuous (fun q : Fin n → ℝ×ℝ => q i)))
       (continuous_fst.comp (continuous_apply j : Continuous (fun q : Fin n → ℝ×ℝ => q j)))).measurableSet.compl
  convert hc using 1
  ext q
  simp [h]

theorem joint_abt_planar_chart_fst_inj (k : ℤ) :
    ∀ᵐ q ∂jointABTPlanarChartLaw k, Function.Injective (fun i => (q.2 i).1) :=
  abt_planar_chart_w_prop k _ abt_planar_chart_inj_measurable
    (abt_planar_iid_fst_inj k)

private theorem abt_planar_chart_support (k : ℤ) :
    ∀ᵐ q ∂jointABTPlanarChartLaw k, ∀ i, q.2 i ∈ jointABTDyadicPlane k := by
  have sm : MeasurableSet (jointABTDyadicPlane k) := measurable_fst measurableSet_Ioc
  have hs : ∀ᵐ x ∂jointABTPlanarChartMeasure k, x ∈ jointABTDyadicPlane k :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem sm)
  apply abt_planar_chart_w_prop k
  · intro n
    have hh := MeasurableSet.iInter (fun i : Fin n => measurable_pi_apply i sm)
    convert hh using 1
    ext q
    simp
  · intro n
    exact ae_all_iff.mpr (fun i : Fin n => (Measure.tendsto_eval_ae_ae (i := i) (μ := fun _ : Fin n => jointABTPlanarChartMeasure k)).eventually hs)

private theorem abt_planar_ae_eval (k : ℤ) (P : ABTChart (ℝ×ℝ) → Prop)
    (pm : MeasurableSet {q | P q}) (hP : ∀ᵐ q ∂jointABTPlanarChartLaw k, P q) :
    ∀ᵐ q ∂jointABTPlanarLaw, P (q k) := by
  have hh : ∀ᵐ z ∂jointABTPlanarLaw.map (fun q => q k), P z := by
    rwa [joint_abt_planar_law_eval]
  exact (ae_map_iff (measurable_pi_apply k).aemeasurable pm).mp hh

/-- Distinct labels of the countable planar chart process have distinct
rate coordinates, almost surely. -/
theorem joint_abt_planar_global_fst_inj :
    ∀ᵐ q ∂jointABTPlanarLaw,
      Function.Injective (fun i : Sigma (fun k : ℤ => Fin (q k).1) =>
        ((q i.1).2 i.2).1) := by
  have within : ∀ᵐ q ∂jointABTPlanarLaw, ∀ k : ℤ,
      Function.Injective (fun i => ((q k).2 i).1) := by
    apply ae_all_iff.mpr
    intro k
    apply abt_planar_ae_eval k _ _ (joint_abt_planar_chart_fst_inj k)
    apply MeasurableSpace.measurableSet_iInf.mpr
    exact abt_planar_chart_inj_measurable
  have support : ∀ᵐ q ∂jointABTPlanarLaw, ∀ (k : ℤ) i,
      (q k).2 i ∈ jointABTDyadicPlane k :=
    ae_all_iff.mpr (fun k => abt_planar_ae_eval k _
      (abt_chart_allin_measurable (measurable_fst measurableSet_Ioc)) (abt_planar_chart_support k))
  filter_upwards [within,support] with q hq hs
  rintro ⟨k,i⟩ ⟨l,j⟩ eq
  have e : k = l := by
    by_contra ne
    have d := joint_abt_dyadic_rate_pairwise ne
    change ((q k).2 i).1 = ((q l).2 j).1 at eq
    have hl : ((q l).2 j).1 ∈ jointABTDyadicRate l := hs l j
    exact (Set.disjoint_left.mp d) (hs k i) (eq.symm ▸ hl)
  subst l
  exact congrArg (Sigma.mk k) (hq k eq)

end
end Erdos708
