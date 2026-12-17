import Erdos708.JointABTActualTail
namespace Erdos708
open MeasureTheory Set Real Finset Filter
open scoped ENNReal Topology
noncomputable section

/-- At almost every configuration the mark load above a rate c tends to zero as c grows. -/
theorem joint_abt_planar_high_tail_zero :
    ∀ᵐ q ∂jointABTPlanarLaw, Tendsto
      (fun c : ℝ => jointABTGlobalLoad (jointABTRateTailWeight c) q) atTop (𝓝 0) := by
  classical
  filter_upwards [joint_abt_global_load_summable_ae (jointABTRateTailWeight 1)
    (joint_abt_rate_tail_weight_measurable 1) (joint_abt_rate_tail_weight_nonnegative 1)
    (joint_abt_rate_tail_weight_integrable 1 zero_lt_one)] with q hq
  let f (c : ℝ) (k : ℤ) := jointABTChartLoad (jointABTRateTailWeight c) (q k)
  have nn (c : ℝ) (k : ℤ) : 0 ≤ f c k :=
    sum_nonneg (fun _ _ => joint_abt_rate_tail_weight_nonnegative _ _)
  have mono {c : ℝ} (hc : 1 ≤ c) (k : ℤ) : f c k ≤ f 1 k := by
    apply sum_le_sum
    intro i _
    unfold jointABTRateTailWeight
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso; exact h2 (hc.trans_lt h1)
    · exact le_max_right _ _
    · exact le_rfl
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  obtain ⟨J,hJ⟩ := ((Metric.tendsto_nhds.mp
    (tendsto_tsum_compl_atTop_zero (f 1)) ε hp)).exists
  have hj : (∑' (k : { x // x ∉ J }), f 1 k) < ε := by
    exact (le_abs_self _).trans_lt (by simpa only [Real.dist_eq,sub_zero] using hJ)
  let d : ℝ := max 1 (∑ k ∈ J, ∑ i, |((q k).2 i).1|)
  filter_upwards [eventually_ge_atTop d] with c hc
  have fc : Summable (f c) := Summable.of_nonneg_of_le (nn c) (mono ((le_max_left _ _).trans hc)) hq
  have hz : ∑ k ∈ J, f c k = 0 := by
    apply sum_eq_zero
    intro k hk
    apply sum_eq_zero
    intro i hi
    have h1 : |((q k).2 i).1| ≤ ∑ j, |((q k).2 j).1| :=
      single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin (q k).1))) =>
        abs_nonneg (((q k).2 j).1)) hi
    have h2 : (∑ j, |((q k).2 j).1|) ≤ ∑ l ∈ J, ∑ j, |((q l).2 j).1| :=
      single_le_sum (f := fun l => ∑ j, |((q l).2 j).1|)
        (fun l _ => sum_nonneg (fun j _ => abs_nonneg (((q l).2 j).1))) hk
    have le : ((q k).2 i).1 ≤ c :=
      (le_abs_self _).trans (h1.trans (h2.trans ((le_max_right _ _).trans hc)))
    exact if_neg (not_lt.mpr le)
  have bound : (∑' k, f c k) < ε := by
    rw [← fc.sum_add_tsum_subtype_compl J, hz, zero_add]
    exact ((fc.comp_injective Subtype.coe_injective).tsum_le_tsum
      (fun (k : { x // x ∉ J }) => mono ((le_max_left _ _).trans hc) (k:ℤ)) (hq.comp_injective Subtype.coe_injective)).trans_lt hj
  change dist (∑' k, f c k) 0 < ε
  rwa [Real.dist_eq,sub_zero,abs_of_nonneg (tsum_nonneg (nn c))]

end
end Erdos708
