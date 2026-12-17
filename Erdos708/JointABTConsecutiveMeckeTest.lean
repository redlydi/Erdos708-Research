import Erdos708.JointABTGlobalMecke
import Erdos708.JointABTVoidTailLaw

namespace Erdos708
open MeasureTheory Set Real Finset Filter
open scoped ENNReal Topology
noncomputable section

/-- Measurability of the chart load even when the weight carries a
measurable parameter, as happens at sampled rates in the Mecke integral. -/
theorem joint_abt_parametric_load_measurable {Y : Type*} [MeasurableSpace Y]
    (w : Y × (ℝ×ℝ) → ℝ) (wm : Measurable w) (wn : ∀ p, 0≤w p) :
    Measurable (fun p : Y × JointABTPlanarConfiguration =>
      jointABTGlobalLoad (fun z => w (p.1,z)) p.2) := by
  classical
  let Q := JointABTPlanarConfiguration
  let B (k : ℤ) (n : ℕ) (p : Y×Q) : ℝ≥0∞ :=
    if (p.2 k).1=n then ∑ i : Fin n, ENNReal.ofReal (w (p.1,abtChartFixed n (p.2 k) i)) else 0
  have Bm (k : ℤ) (n : ℕ) : Measurable (B k n) := by
    have ch : Measurable (fun p : Y×Q => p.2 k) :=
      (measurable_pi_apply k).comp measurable_snd
    have hlen : Measurable (fun p : Y×Q => (p.2 k).1) := abt_chart_length_measurable.comp ch
    have hfix : Measurable (fun p : Y×Q => abtChartFixed n (p.2 k)) :=
      (abt_chart_fixed_measurable n).comp ch
    refine Measurable.ite (hlen (measurableSet_singleton n)) ?_ measurable_const
    exact Finset.measurable_sum _ fun i _ =>
      ENNReal.measurable_ofReal.comp (wm.comp
        (measurable_fst.prodMk ((measurable_pi_apply i).comp hfix)))
  have eq (k : ℤ) (p : Y×Q) :
      ∑' n, B k n p=ENNReal.ofReal (jointABTChartLoad (fun z => w (p.1,z)) (p.2 k)) := by
    rw [tsum_eq_single (p.2 k).1]
    · unfold B jointABTChartLoad
      rw [if_pos rfl,ENNReal.ofReal_sum_of_nonneg (fun _ _ => wn _)]
      generalize hq : p.2 k=z
      obtain ⟨len,pts⟩ := z
      simp [abtChartFixed]
    · intro n ne
      simp [B,Ne.symm ne]
  have summableF (p : Y×Q) :
      (∑' k, ∑' n, B k n p).toReal=jointABTGlobalLoad (fun z => w (p.1,z)) p.2 := by
    simp_rw [eq]
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    unfold jointABTGlobalLoad
    congr 1
    funext k
    exact ENNReal.toReal_ofReal (Finset.sum_nonneg (fun _ _ => wn _))
  rw [← show (fun p : Y×Q => (∑' k, ∑' n, B k n p).toReal)=_ from funext summableF]
  exact (Measurable.ennreal_tsum (fun k => Measurable.ennreal_tsum (Bm k))).ennreal_toReal

/-- Selected points in descending rate order on the positive half-line. -/
def jointABTSelectedOrdered (n : ℕ) (z : Fin (n+1) → ℝ×ℝ) : Prop :=
  StrictAnti (fun i => (z i).1) ∧ 0 < (z (Fin.last n)).1

/-- The selected increments and starting tail determine consecutive positions. -/
def jointABTSelectedPositions (n : ℕ) (z : Fin (n+1)→ℝ×ℝ) (x : ℝ) :
    Fin (n+2)→ℝ := fun i =>
  x + ∑ j : Fin i.val, (z ⟨j.val,by omega⟩).2

private theorem abt_selected_positions_measurable (n : ℕ) :
    Measurable (fun p : (Fin (n+1)→ℝ×ℝ)×ℝ => jointABTSelectedPositions n p.1 p.2) := by
  refine measurable_pi_lambda _ fun i => ?_
  unfold jointABTSelectedPositions
  refine measurable_snd.add (Finset.measurable_sum _ fun j _ => ?_)
  exact ((measurable_pi_apply _).comp measurable_fst).snd

private theorem abt_selected_ordered_measurable (n : ℕ) :
    MeasurableSet {z : Fin (n+1)→ℝ×ℝ | jointABTSelectedOrdered n z} := by
  have HE : {z : Fin (n+1)→ℝ×ℝ | jointABTSelectedOrdered n z}=
      (⋂ i : Fin (n+1), ⋂ j : Fin (n+1), ⋂ _h : i<j,
        {z : Fin (n+1)→ℝ×ℝ | (z j).1<(z i).1}) ∩
      {z : Fin (n+1)→ℝ×ℝ | 0<(z (Fin.last n)).1} := by
    ext z
    simp [jointABTSelectedOrdered,StrictAnti]
  rw [HE]
  refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply j).fst (measurable_pi_apply i).fst).inter ?_
  exact measurableSet_lt measurable_const (measurable_pi_apply (Fin.last n)).fst

/-- The ABT test after selecting and removing the candidate intervening
rate points: the lower strip of the residual configuration must be empty. -/
def jointABTConsecutiveDeleteTest (n : ℕ) (g : (Fin (n+2)→ℝ)→ℝ≥0∞)
    (p : (Fin (n+1)→ℝ×ℝ)×JointABTPlanarConfiguration) : ℝ≥0∞ := by
  classical
  exact if jointABTSelectedOrdered n p.1 ∧
      p.2∈jointABTRateWindowVoid (p.1 (Fin.last n)).1 (p.1 0).1 then
    g (jointABTSelectedPositions n p.1
      (jointABTGlobalLoad (jointABTRateTailWeight (p.1 0).1) p.2))
    else 0

theorem joint_abt_consecutive_delete_test_measurable (n : ℕ)
    (g : (Fin (n+2)→ℝ)→ℝ≥0∞) (gm : Measurable g) :
    Measurable (jointABTConsecutiveDeleteTest n g) := by
  let Y := Fin (n+1)→ℝ×ℝ
  let Q := JointABTPlanarConfiguration
  let u (z : Y×(ℝ×ℝ)) := jointABTRateWindowCountWeight (z.1 (Fin.last n)).1 (z.1 0).1 z.2
  let v (z : Y×(ℝ×ℝ)) := jointABTRateTailWeight (z.1 0).1 z.2
  have rate (j : Fin (n+1)) : Measurable (fun z : Y×(ℝ×ℝ) => (z.1 j).1) :=
    ((measurable_pi_apply j).comp measurable_fst).fst
  have pM : Measurable (fun z : Y×(ℝ×ℝ) => z.2.1) := measurable_snd.fst
  have uM : Measurable u := by
    unfold u jointABTRateWindowCountWeight
    exact measurable_const.ite
      ((measurableSet_lt (rate (Fin.last n)) pM).inter (measurableSet_le pM (rate 0)))
      measurable_const
  have vM : Measurable v := by
    unfold v jointABTRateTailWeight
    exact (measurable_snd.snd.max measurable_const).ite
      (measurableSet_lt (rate 0) pM) measurable_const
  have u0 (z : Y×(ℝ×ℝ)) : 0≤u z := by unfold u jointABTRateWindowCountWeight; split_ifs <;> norm_num
  have v0 (z : Y×(ℝ×ℝ)) : 0≤v z := joint_abt_rate_tail_weight_nonnegative _ _
  have U := joint_abt_parametric_load_measurable u uM u0
  have V := joint_abt_parametric_load_measurable v vM v0
  unfold jointABTConsecutiveDeleteTest
  apply Measurable.ite _ (gm.comp ((abt_selected_positions_measurable n).comp (measurable_fst.prodMk V)))
    measurable_const
  have defect : MeasurableSet {p : Y×Q |
      p.2∈jointABTRateWindowVoid (p.1 (Fin.last n)).1 (p.1 0).1} :=
    measurableSet_eq_fun U measurable_const
  exact ((abt_selected_ordered_measurable n).preimage measurable_fst).inter defect

/-- The selected-rate integration kernel after the independent
strip-void and initial-tail calculation. -/
def jointABTConsecutiveTailKernel (n : ℕ) (g : (Fin (n+2)→ℝ)→ℝ≥0∞)
    (z : Fin (n+1)→ℝ×ℝ) : ℝ≥0∞ := by
  classical
  exact if jointABTSelectedOrdered n z then
    ENNReal.ofReal ((z (Fin.last n)).1/(z 0).1)*
      ∫⁻ x, g (jointABTSelectedPositions n z x) ∂jointABTRateMarkMeasure (z 0).1
    else 0

/-- Ordered global Mecke followed by the exact strip-void/initial-tail
law. The remaining integrations are over selected planar points and
the single initial exponential coordinate, not over configurations. -/
theorem joint_abt_consecutive_test_mecke (n : ℕ)
    (g : (Fin (n+2)→ℝ)→ℝ≥0∞) (gm : Measurable g) :
    (∫⁻ q, abtOrderedDelete (n+1) (jointABTConsecutiveDeleteTest n g) q ∂jointABTPlanarLaw) =
      ∫⁻ z, jointABTConsecutiveTailKernel n g z
        ∂Measure.pi (fun _ : Fin (n+1) => jointABTPlanarTail 0) := by
  classical
  rw [joint_abt_ordered_global_mecke_product _ _ (joint_abt_consecutive_delete_test_measurable n g gm)]
  apply lintegral_congr
  intro z
  unfold jointABTConsecutiveTailKernel
  by_cases hz : jointABTSelectedOrdered n z
  · rw [if_pos hz]
    let a := (z 0).1
    let b := (z (Fin.last n)).1
    let A := jointABTRateWindowVoid b a
    have ba : b≤a := hz.1.antitone (Fin.zero_le _)
    have bp : 0<b := hz.2
    have am : MeasurableSet A := joint_abt_rate_window_void_measurable b a
    let H : ℝ→ℝ≥0∞ := fun x => g (jointABTSelectedPositions n z x)
    have Hm : Measurable H := gm.comp ((abt_selected_positions_measurable n).comp
      (measurable_const.prodMk measurable_id))
    let P := jointABTGlobalLoad (jointABTRateTailWeight a)
    have Pm : Measurable P := joint_abt_global_load_measurable _
      (joint_abt_rate_tail_weight_measurable a) (joint_abt_rate_tail_weight_nonnegative a)
    have ie (q : JointABTPlanarConfiguration) :
        jointABTConsecutiveDeleteTest n g (z,q) = A.indicator (H ∘ P) q := by
      by_cases h : q∈A
      · simp [jointABTConsecutiveDeleteTest,hz,h,A,H,P,a,b]
      · simp [jointABTConsecutiveDeleteTest,hz,h,A,H,P,a,b]
    simp_rw [ie]
    rw [lintegral_indicator am]
    change (∫⁻ q, H (P q) ∂jointABTPlanarLaw.restrict A) =
      ENNReal.ofReal (b/a)*∫⁻ x,H x ∂jointABTRateMarkMeasure a
    rw [← lintegral_map Hm Pm]
    change (∫⁻ x,H x ∂((jointABTPlanarLaw.restrict (jointABTRateWindowVoid b a)).map
      (jointABTGlobalLoad (jointABTRateTailWeight a)))) = _
    rw [joint_abt_rate_tail_void_factored_law b a a bp ba le_rfl,lintegral_smul_measure]
    rfl
  · simp [jointABTConsecutiveDeleteTest,hz]

end
end Erdos708
