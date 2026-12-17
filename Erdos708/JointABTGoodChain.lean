import Erdos708.JointABTIndexChart
import Erdos708.JointABTPlanarNoTies
import Erdos708.JointABTOccupied
import Erdos708.JointABTHighTail
import Erdos708.JointABTLowTail
namespace Erdos708
open MeasureTheory Set Real Finset Filter
open scoped ENNReal Topology
noncomputable section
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

theorem joint_abt_planar_dyadic_support :
    ∀ᵐ q ∂jointABTPlanarLaw, ∀ (k : ℤ) i,
      (q k).2 i ∈ jointABTDyadicPlane k :=
    ae_all_iff.mpr (fun k => abt_planar_ae_eval k _
      (abt_chart_allin_measurable (measurable_fst measurableSet_Ioc)) (abt_planar_chart_support k))

theorem joint_abt_planar_avoids_null (S : Set (ℝ×ℝ)) (sm : MeasurableSet S)
    (nm : jointABTPlanarTail 0 S = 0) :
    ∀ᵐ q ∂jointABTPlanarLaw, ∀ (k : ℤ) (i : Fin (q k).1), (q k).2 i ∉ S := by
  classical
  let f : ℝ×ℝ → ℝ≥0∞ := S.indicator (fun _ => 1)
  have fm : Measurable f := measurable_const.indicator sm
  let g : ABTChart (ℝ×ℝ) → ℝ≥0∞ := fun z => ∑ i, f (z.2 i)
  have gm : Measurable g := by
    intro A hA
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro n
    change MeasurableSet ((fun x : Fin n → ℝ×ℝ => ∑ i, f (x i)) ⁻¹' A)
    exact (Finset.measurable_sum _ fun i _ => fm.comp (measurable_pi_apply i)) hA
  have m : (∫⁻ q : JointABTPlanarConfiguration, ∑' k : ℤ, g (q k) ∂jointABTPlanarLaw) = 0 := by
    change (∫⁻ q : JointABTPlanarConfiguration, ∑' k : ℤ, ∑ i, f ((q k).2 i) ∂jointABTPlanarLaw) = 0
    rw [joint_abt_global_campbell f fm]
    unfold f
    rw [lintegral_indicator sm, lintegral_const, one_mul, Measure.restrict_apply_univ, nm]
  have mm : Measurable (fun q : JointABTPlanarConfiguration => ∑' k : ℤ, g (q k)) :=
    Measurable.ennreal_tsum (fun k => gm.comp (measurable_pi_apply k))
  have hz := (lintegral_eq_zero_iff mm).mp m
  filter_upwards [hz] with q hq k i
  intro hS
  have onef : f ((q k).2 i) = 1 := by simp [f,hS]
  have le : f ((q k).2 i) ≤ ∑' k : ℤ, g (q k) :=
    (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => zero_le (f ((q k).2 j))) (Finset.mem_univ i)).trans
      (ENNReal.le_tsum k)
  rw [hq, onef] at le
  exact one_ne_zero (le_antisymm le bot_le)


theorem joint_abt_planar_no_fixed_rate (a : ℝ) :
    ∀ᵐ q ∂jointABTPlanarLaw, ∀ (k : ℤ) (i : Fin (q k).1), ((q k).2 i).1 ≠ a := by
  apply joint_abt_planar_avoids_null (Prod.fst ⁻¹' ({a} : Set ℝ))
    (measurable_fst (measurableSet_singleton a))
  rw [← Measure.map_apply measurable_fst (measurableSet_singleton a), joint_abt_planar_full_fst]
  unfold jointABTProjectedTail
  exact (withDensity_absolutelyContinuous _ _).trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self) (measure_singleton a)

theorem joint_abt_planar_size_positive :
    ∀ᵐ q ∂jointABTPlanarLaw, ∀ (k : ℤ) (i : Fin (q k).1), 0 < ((q k).2 i).2 := by
  have h := joint_abt_planar_avoids_null (Prod.snd ⁻¹' (Ioi (0 : ℝ))ᶜ)
    (measurable_snd measurableSet_Ioi.compl) (by
      rw [← Measure.map_apply measurable_snd measurableSet_Ioi.compl, joint_abt_planar_tail_snd]
      unfold jointABTProjectedTail
      exact withDensity_absolutelyContinuous _ _
        (by rw [Measure.restrict_apply measurableSet_Ioi.compl, Set.compl_inter_self, measure_empty]))
  filter_upwards [h] with q hq k i
  exact not_not.mp (hq k i)

/-- The active raw labels enumerate exactly the existing finite chart entries. -/
def jointABTPlanarLabelEquiv (q : JointABTPlanarConfiguration) :
    (Σ k : ℤ, Fin (q k).1) ≃ {j // jointABTPlanarActive q j} where
  toFun p := ⟨Encodable.encode (p.1,p.2.val),
    (joint_abt_planar_active_encode q p.1 p.2.val).mpr p.2.isLt⟩
  invFun j := ⟨(jointABTPlanarLabel j.val).1,⟨(jointABTPlanarLabel j.val).2,j.property.2⟩⟩
  left_inv := by
    rintro ⟨k,j⟩
    have h := joint_abt_planar_label_encode k j.val
    apply Sigma.ext (congrArg Prod.fst h)
    exact (Fin.heq_ext_iff (congrArg (fun (t : ℤ × ℕ) => (q t.1).1) h)).mpr (congrArg Prod.snd h)
  right_inv := fun j => Subtype.ext j.property.1

theorem joint_abt_planar_label_equiv_point (q : JointABTPlanarConfiguration)
    (j : Σ k : ℤ, Fin (q k).1) :
    jointABTPlanarPoint (jointABTPlanarLabelEquiv q j).val q = (q j.1).2 j.2 :=
  joint_abt_planar_point_encode q j.1 j.2

private theorem abt_rate_band_finite (q : JointABTPlanarConfiguration)
    (hs : ∀ (k : ℤ) i, (q k).2 i ∈ jointABTDyadicPlane k) (u v : ℝ) :
    {j | jointABTPlanarActive q j ∧ u ≤ jointABTPlanarLogRate j q ∧
      jointABTPlanarLogRate j q ≤ v}.Finite := by
  obtain ⟨a,ha⟩ : ∃ k : ℤ, exp (u-1) ∈ jointABTDyadicRate k := by
    apply Set.mem_iUnion.mp
    rw [joint_abt_dyadic_rate_union]
    exact exp_pos _
  obtain ⟨b,hb⟩ : ∃ k : ℤ, exp (v-1) ∈ jointABTDyadicRate k := by
    apply Set.mem_iUnion.mp
    rw [joint_abt_dyadic_rate_union]
    exact exp_pos _
  let f (z : Σ k : (Set.Icc a b : Set ℤ), Fin (q k.val).1) : ℕ :=
    (jointABTPlanarLabelEquiv q ⟨z.1.val,z.2⟩).val
  haveI : Finite (Set.Icc a b : Set ℤ) := (Set.finite_Icc a b).to_subtype
  apply (Set.finite_range f).subset
  rintro j ⟨ja,jlo,jhi⟩
  let z := (jointABTPlanarLabelEquiv q).symm ⟨j,ja⟩
  have ze : (jointABTPlanarLabelEquiv q z).val = j :=
    congrArg Subtype.val ((jointABTPlanarLabelEquiv q).apply_symm_apply ⟨j,ja⟩)
  have he : jointABTPlanarPoint j q = (q z.1).2 z.2 :=
    ze ▸ joint_abt_planar_label_equiv_point q z
  have hz : (2:ℝ)^z.1 < ((q z.1).2 z.2).1 ∧ ((q z.1).2 z.2).1 ≤ (2:ℝ)^(z.1+1) := hs _ _
  have p := (zpow_pos (by norm_num : (0:ℝ)<2) z.1).trans hz.1
  unfold jointABTPlanarLogRate at jlo jhi
  rw [he] at jlo jhi
  have L : exp (u-1) ≤ ((q z.1).2 z.2).1 := by
    rw [← exp_log p,exp_le_exp]
    linarith
  have U : ((q z.1).2 z.2).1 ≤ exp (v-1) := by
    rw [← exp_log p,exp_le_exp]
    linarith
  have lo : a ≤ z.1 := by
    by_contra! h
    exact (not_lt_of_ge L) ((hz.2.trans (zpow_le_zpow_right₀ (by norm_num)
      (show z.1+1 ≤ a by omega))).trans_lt ha.1)
  have hi : z.1 ≤ b := by
    by_contra! h
    exact (not_lt_of_ge (U.trans hb.2))
      ((zpow_le_zpow_right₀ (by norm_num) (show b+1 ≤ z.1 by omega)).trans_lt hz.1)
  exact ⟨⟨⟨z.1,lo,hi⟩,z.2⟩,ze⟩

private theorem abt_planar_tail_summable :
    ∀ᵐ q ∂jointABTPlanarLaw, ∀ c : ℝ, 0 < c →
      Summable (fun k : ℤ => jointABTChartLoad (jointABTRateTailWeight c) (q k)) := by
  have H := ae_all_iff.mpr (fun k : ℤ => joint_abt_global_load_summable_ae
    (jointABTRateTailWeight ((2 : ℝ)^k)) (joint_abt_rate_tail_weight_measurable _)
    (joint_abt_rate_tail_weight_nonnegative _) (joint_abt_rate_tail_weight_integrable _
      (zpow_pos (by norm_num) _)))
  filter_upwards [H] with q hq c cp
  obtain ⟨k,hk⟩ : ∃ k : ℤ, c ∈ jointABTDyadicRate k := by
    apply Set.mem_iUnion.mp
    rw [joint_abt_dyadic_rate_union]
    exact cp
  apply Summable.of_nonneg_of_le _ _ (hq k)
  · intro l
    exact sum_nonneg (fun _ _ => joint_abt_rate_tail_weight_nonnegative _ _)
  · intro l
    apply sum_le_sum
    intro i _
    unfold jointABTRateTailWeight
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact False.elim (h2 (hk.1.trans h1))
    · exact le_max_right _ _
    · exact le_rfl

private theorem abt_planar_tail_enn (q : JointABTPlanarConfiguration)
    (hs : ∀ (k : ℤ) i, 0 < ((q k).2 i).2) (c : ℝ)
    (summ : Summable (fun k : ℤ => jointABTChartLoad (jointABTRateTailWeight c) (q k))) :
    (∑' j : {n // jointABTPlanarActive q n},
      if c < (jointABTPlanarPoint j.val q).1
      then ENNReal.ofReal (jointABTPlanarPoint j.val q).2 else 0) =
      ENNReal.ofReal (jointABTGlobalLoad (jointABTRateTailWeight c) q) := by
  rw [← Equiv.tsum_eq (jointABTPlanarLabelEquiv q), ENNReal.tsum_sigma']
  unfold jointABTGlobalLoad
  have nn (k : ℤ) : 0 ≤ jointABTChartLoad (jointABTRateTailWeight c) (q k) :=
    sum_nonneg (fun _ _ => joint_abt_rate_tail_weight_nonnegative _ _)
  rw [ENNReal.ofReal_tsum_of_nonneg nn summ]
  apply tsum_congr
  intro k
  rw [tsum_fintype]
  unfold jointABTChartLoad
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => joint_abt_rate_tail_weight_nonnegative _ _)]
  apply sum_congr rfl
  intro i _
  rw [joint_abt_planar_label_equiv_point]
  simp only [jointABTRateTailWeight, max_eq_left (hs k i).le]
  split_ifs <;> simp


private theorem abt_chain_rate_limits (a : ℤ → ℝ)
    (ord : StrictAnti a) (pos : ∀ i, 0 < a i)
    (sides : ∀ c : ℝ, 0 < c → (∃ i, c < a i) ∧ (∃ i, a i < c)) :
    Tendsto (fun i : ℤ => a (i+1)) atBot atTop ∧
      Tendsto (fun i : ℤ => a (i+1)) atTop (𝓝[>] 0) := by
  have anti : Antitone (fun i : ℤ => a (i+1)) := by
    intro i j h
    exact ord.antitone (add_le_add_right h 1)
  constructor
  · apply (tendsto_atBot_atTop_iff_of_antitone anti).mpr
    intro b
    obtain ⟨i,h⟩ := (sides (max b 1) (zero_lt_one.trans_le (le_max_right _ _))).1
    exact ⟨i-1, by simpa only [sub_add_cancel] using ((le_max_left _ _).trans h.le)⟩
  · apply tendsto_inf.mpr
    refine ⟨tendsto_order.mpr ⟨?_,?_⟩, tendsto_principal.mpr
      (Eventually.of_forall (fun i => pos (i+1)))⟩
    · intro b hb'
      exact Eventually.of_forall (fun i => hb'.trans (pos (i+1)))
    · intro b hb'
      obtain ⟨i,h⟩ := (sides b hb').2
      filter_upwards [eventually_ge_atTop (i-1)] with l hl
      exact (ord.antitone (show i ≤ l+1 by omega)).trans_lt h

set_option maxHeartbeats 1200000 in
/-- The selected chain is an exhaustive order of the active planar samples;
its positive cumulative positions are strictly increasing, finite, and
exhaust the positive axis at the two ends. -/
theorem joint_abt_planar_chain_good :
    ∀ᵐ q ∂jointABTPlanarLaw,
      (∀ j, jointABTPlanarActive q j →
        0 < (jointABTPlanarPoint j q).1 ∧ 0 < (jointABTPlanarPoint j q).2) ∧
      (∀ u v : ℝ, {j | jointABTPlanarActive q j ∧ u ≤ jointABTPlanarLogRate j q ∧
        jointABTPlanarLogRate j q ≤ v}.Finite) ∧
      (∀ j, jointABTPlanarActive q j → jointABTPlanarLogRate j q ≠ 1) ∧
      Set.range (fun i => jointABTIndex jointABTPlanarLogRate jointABTPlanarActive i q) =
        {j | jointABTPlanarActive q j} ∧
      StrictAnti (fun i => (jointABTPlanarOrdered i q).1) ∧
      (∀ i, jointABTCumulativeENN (fun j q' => (jointABTPlanarOrdered j q').2) i q ≠ ⊤) ∧
      (∀ i, 0 < jointABTPlanarX i q) ∧
      StrictMono (fun i => jointABTPlanarX i q) ∧
      Tendsto (fun i => jointABTPlanarX i q) atBot (𝓝 0) ∧
      Tendsto (fun i => jointABTPlanarX i q) atTop atTop := by
  filter_upwards [joint_abt_planar_dyadic_support, joint_abt_planar_size_positive,
    joint_abt_planar_global_fst_inj, joint_abt_planar_no_fixed_rate 1,
    joint_abt_planar_rates_both_sides_of_support joint_abt_planar_dyadic_support,
    abt_planar_tail_summable, joint_abt_planar_high_tail_zero, joint_abt_planar_low_tail_infty]
    with q hd hy ht ha hb hs hhigh hlow
  let e := jointABTPlanarLabelEquiv q
  let idx := fun i => jointABTIndex jointABTPlanarLogRate jointABTPlanarActive i q
  let r := fun j => (jointABTPlanarPoint j q).1
  let m := fun j => (jointABTPlanarPoint j q).2
  have E (j : {j // jointABTPlanarActive q j}) :
      jointABTPlanarPoint j.val q = (q (e.symm j).1).2 (e.symm j).2 := by
    have P := congrArg (fun x : {j // jointABTPlanarActive q j} =>
      jointABTPlanarPoint x.val q) (e.apply_symm_apply j)
    exact P.symm.trans (joint_abt_planar_label_equiv_point q (e.symm j))
  have pos (j) (hj : jointABTPlanarActive q j) : 0 < r j ∧ 0 < m j := by
    have H := E ⟨j,hj⟩
    change 0 < (jointABTPlanarPoint j q).1 ∧ 0 < (jointABTPlanarPoint j q).2
    rw [H]
    exact ⟨(zpow_pos (by norm_num) _).trans (hd _ _).1,hy _ _⟩
  have diffuse (j k) (hj : jointABTPlanarActive q j) (hk : jointABTPlanarActive q k)
      (h : jointABTPlanarLogRate j q = jointABTPlanarLogRate k q) : j = k := by
    change 1 + log (r j) = 1 + log (r k) at h
    have hlog : log (r j) = log (r k) := add_left_cancel h
    have H : r j = r k := by
      simpa only [exp_log (pos j hj).1, exp_log (pos k hk).1] using congrArg exp hlog
    change (jointABTPlanarPoint j q).1 = (jointABTPlanarPoint k q).1 at H
    rw [E ⟨j,hj⟩,E ⟨k,hk⟩] at H
    exact congrArg Subtype.val (e.symm.injective (ht H))
  have anchor j (hj : jointABTPlanarActive q j) : jointABTPlanarLogRate j q ≠ 1 := by
    intro h
    have H : log (r j) = 0 := by
      change 1 + log (r j) = 1 at h
      linarith
    have J : (jointABTPlanarPoint j q).1 = 1 := by
      change r j = 1
      simpa only [exp_log (pos j hj).1,exp_zero] using congrArg exp H
    rw [E ⟨j,hj⟩] at J
    exact ha _ _ J
  have sides c (cp : 0 < c) : (∃ j, jointABTPlanarActive q j ∧ c < r j) ∧
      (∃ j, jointABTPlanarActive q j ∧ r j < c) := by
    obtain ⟨⟨k,i,h⟩,⟨l,j,g⟩⟩ := hb c cp
    exact ⟨⟨(e ⟨k,i⟩).val,(e ⟨k,i⟩).property,
        by change c < (jointABTPlanarPoint (jointABTPlanarLabelEquiv q ⟨k,i⟩).val q).1; rwa [joint_abt_planar_label_equiv_point]⟩,
      ⟨(e ⟨l,j⟩).val,(e ⟨l,j⟩).property,
        by change (jointABTPlanarPoint (jointABTPlanarLabelEquiv q ⟨l,j⟩).val q).1 < c; rwa [joint_abt_planar_label_equiv_point]⟩⟩
  have low (c : ℝ) : ∃ j, jointABTPlanarActive q j ∧ jointABTPlanarLogRate j q < c := by
    obtain ⟨j,hj,h⟩ := (sides (exp (c-1)) (exp_pos _)).2
    have h' := (log_lt_log_iff (pos _ hj).1 (exp_pos _)).mpr h
    rw [log_exp] at h'
    exact ⟨j,hj,by change 1 + log (r j) < c; linarith⟩
  have high (c : ℝ) : ∃ j, jointABTPlanarActive q j ∧ c < jointABTPlanarLogRate j q := by
    obtain ⟨j,hj,h⟩ := (sides (exp (c-1)) (exp_pos _)).1
    have h' := (log_lt_log_iff (exp_pos _) (pos _ hj).1).mpr h
    rw [log_exp] at h'
    exact ⟨j,hj,by change c < 1 + log (r j); linarith⟩
  have bands := abt_rate_band_finite q hd
  have cover : Set.range idx = {j | jointABTPlanarActive q j} :=
    joint_abt_index_range _ _ q bands low high diffuse anchor
  have active i : jointABTPlanarActive q (idx i) := by
    change idx i ∈ {j | jointABTPlanarActive q j}
    rw [← cover]
    exact ⟨i,rfl⟩
  have ordLog := joint_abt_index_strict_anti jointABTPlanarLogRate jointABTPlanarActive q bands low high
  have ord : StrictAnti (fun i => r (idx i)) := by
    intro i j hij
    apply (log_lt_log_iff (pos _ (active j)).1 (pos _ (active i)).1).mp
    have H := ordLog hij
    change 1 + log (r (idx j)) < 1 + log (r (idx i)) at H
    linarith
  let y := fun j q' => (jointABTPlanarOrdered j q').2
  have T (i : ℤ) : jointABTCumulativeENN y i q =
      ENNReal.ofReal (jointABTGlobalLoad (jointABTRateTailWeight (r (idx (i+1)))) q) := by
    have re := joint_abt_rate_tail_strict_reindex (jointABTPlanarActive q) r m idx cover ord (i+1)
    rw [show i+1-1=i by omega] at re
    exact re.trans (abt_planar_tail_enn q hy _ (hs _ (pos _ (active (i+1))).1))
  have finite i : jointABTCumulativeENN y i q ≠ ⊤ := by rw [T]; exact ENNReal.ofReal_ne_top
  have xpositive i : 0 < jointABTPlanarX i q := by
    change 0 < (jointABTCumulativeENN y i q).toReal
    apply ENNReal.toReal_pos _ (finite i)
    unfold jointABTCumulativeENN
    exact ne_of_gt ((ENNReal.ofReal_pos.mpr (pos _ (active i)).2).trans_le
      (by simpa only [le_rfl, if_true] using
        (ENNReal.le_tsum (f := fun j : ℤ => if j ≤ i then ENNReal.ofReal (y j q) else 0) i)))
  have eq (i : ℤ) : jointABTPlanarX i q =
      jointABTGlobalLoad (jointABTRateTailWeight (r (idx (i+1)))) q := by
    change (jointABTCumulativeENN y i q).toReal = _
    have nonneg : 0 ≤ jointABTGlobalLoad (jointABTRateTailWeight (r (idx (i+1)))) q :=
      tsum_nonneg (fun _ => sum_nonneg (fun _ _ => joint_abt_rate_tail_weight_nonnegative _ _))
    exact (congrArg ENNReal.toReal (T i)).trans (ENNReal.toReal_ofReal nonneg)

  have sidesIdx c (cp : 0 < c) : (∃ i, c < r (idx i)) ∧ (∃ i, r (idx i) < c) := by
    obtain ⟨⟨j,hj,h⟩,⟨k,hk,g⟩⟩ := sides c cp
    have H : j ∈ Set.range idx := by rw [cover]; exact hj
    have G : k ∈ Set.range idx := by rw [cover]; exact hk
    obtain ⟨i,rfl⟩ := H
    obtain ⟨l,rfl⟩ := G
    exact ⟨⟨i,h⟩,⟨l,g⟩⟩
  obtain ⟨Rbot,Rtop⟩ := abt_chain_rate_limits (fun i => r (idx i)) ord
    (fun i => (pos _ (active i)).1) sidesIdx
  refine ⟨pos,bands,anchor,cover,ord,finite,xpositive,
    joint_abt_cumulative_strict_mono y q finite (fun i => (pos _ (active i)).2),?_,?_⟩
  · exact (hhigh.comp Rbot).congr (fun i => (eq i).symm)
  · exact (hlow.comp Rtop).congr (fun i => (eq i).symm)

end
end Erdos708
