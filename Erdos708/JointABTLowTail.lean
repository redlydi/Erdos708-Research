import Erdos708.JointABTActualTail
namespace Erdos708
open MeasureTheory Set Real Finset Filter
open scoped ENNReal Topology
noncomputable section

private theorem abt_rate_mark_cdf_bound (c b : ℝ) (cp : 0<c) :
    jointABTRateMarkMeasure c (Iic b) ≤ ENNReal.ofReal (c*b) := by
  rw [jointABTRateMarkMeasure,if_pos cp,withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioi]
  change (∫⁻ y in Ioc 0 b, ENNReal.ofReal (c*exp (-(c*y)))) ≤ _
  calc
    _ ≤ ∫⁻ _ in Ioc 0 b, ENNReal.ofReal c := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 b) measurableSet_Ioc] with y hy
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right cp.le
        (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg cp.le hy.1.le))))
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul cp.le]

private def abtSmallCutoff (n : ℕ) : ℝ := 1/((n:ℝ)+1)
private theorem abtSmallCutoff_pos (n : ℕ) : 0<abtSmallCutoff n := by
  unfold abtSmallCutoff
  positivity

private theorem abt_small_cutoff_unbounded (b : ℝ) :
    ∀ᵐ q ∂jointABTPlanarLaw, ∃ n, b < jointABTGlobalLoad (jointABTRateTailWeight (abtSmallCutoff n)) q := by
  rw [ae_iff]
  apply le_antisymm _ bot_le
  have t : Tendsto (fun n => ENNReal.ofReal (abtSmallCutoff n*b)) atTop (𝓝 0) := by
    simpa only [zero_mul, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const b)
  apply ge_of_tendsto t
  apply Eventually.of_forall
  intro n
  let c := abtSmallCutoff n
  have cp := abtSmallCutoff_pos n
  let F := jointABTGlobalLoad (jointABTRateTailWeight c)
  have fm := joint_abt_global_load_measurable _ (joint_abt_rate_tail_weight_measurable c)
    (joint_abt_rate_tail_weight_nonnegative c)
  have incl : {q : JointABTPlanarConfiguration | ¬ ∃ m,
      b < jointABTGlobalLoad (jointABTRateTailWeight (abtSmallCutoff m)) q} ⊆ F ⁻¹' Iic b := by
    intro q h
    exact le_of_not_gt (fun hn => h ⟨n,hn⟩)
  apply (measure_mono incl).trans
  rw [← Measure.map_apply fm measurableSet_Iic, joint_abt_actual_rate_tail_law c cp]
  exact abt_rate_mark_cdf_bound c b cp

/-- At almost every configuration the mark load above a rate c tends to infinity as c decreases to zero. -/
theorem joint_abt_planar_low_tail_infty :
    ∀ᵐ q ∂jointABTPlanarLaw, Tendsto
      (fun c : ℝ => jointABTGlobalLoad (jointABTRateTailWeight c) q) (𝓝[>] 0) atTop := by
  have large := ae_all_iff.mpr (fun b : ℕ => abt_small_cutoff_unbounded b)
  have summ := ae_all_iff.mpr (fun n : ℕ =>
    joint_abt_global_load_summable_ae (jointABTRateTailWeight (abtSmallCutoff n))
      (joint_abt_rate_tail_weight_measurable _)
      (joint_abt_rate_tail_weight_nonnegative _)
      (joint_abt_rate_tail_weight_integrable _ (abtSmallCutoff_pos n)))
  filter_upwards [large,summ] with q hq hsum
  let f (c : ℝ) (k : ℤ) := jointABTChartLoad (jointABTRateTailWeight c) (q k)
  have mono {c d : ℝ} (h : c ≤ d) (k : ℤ) : f d k ≤ f c k := by
    apply sum_le_sum
    intro i _
    unfold jointABTRateTailWeight
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso; exact h2 (h.trans_lt h1)
    · exact le_max_right _ _
    · exact le_rfl
  have sf (c : ℝ) (cp : 0<c) : Summable (f c) := by
    obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (eventually_lt_nhds cp)).exists
    exact Summable.of_nonneg_of_le
      (fun k => sum_nonneg (fun _ _ => joint_abt_rate_tail_weight_nonnegative _ _))
      (mono (le_of_lt hn)) (hsum n)
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨m,hm⟩ := exists_nat_ge b
  obtain ⟨n,hn⟩ := hq m
  have cp := abtSmallCutoff_pos n
  have hlt : ∀ᶠ c : ℝ in 𝓝[>] 0, c < abtSmallCutoff n :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds cp)
  filter_upwards [hlt,self_mem_nhdsWithin] with c hc hc0
  exact hm.trans (hn.le.trans ((hsum n).tsum_mono (sf c hc0) (mono hc.le)))

end
end Erdos708
