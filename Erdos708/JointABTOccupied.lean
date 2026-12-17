import Erdos708.JointABTPlanarConfiguration
namespace Erdos708
open MeasureTheory Set Real Finset Filter
open scoped ENNReal
noncomputable section

private def abtEmptyChart : Set (ABTChart (ℝ×ℝ)) := abtChartAllIn ∅

private theorem abt_empty_chart_iff (z : ABTChart (ℝ×ℝ)) :
    z ∈ abtEmptyChart ↔ z.1 = 0 := by
  constructor
  · intro h
    by_contra hn
    exact h ⟨0,Nat.pos_of_ne_zero hn⟩
  · rcases z with ⟨n,q⟩
    intro h
    change n = 0 at h
    subst n
    exact fun i => Fin.elim0 i

private theorem abt_empty_chart_probability (k : ℤ) :
    jointABTPlanarChartLaw k abtEmptyChart = 1/2 := by
  unfold jointABTPlanarChartLaw abtEmptyChart
  have h := abt_finite_poisson_chart_void (Real.toNNReal (log 2))
    (jointABTPlanarChartMeasure k) (S := Set.univ) MeasurableSet.univ
  simp only [compl_univ, measure_univ, ENNReal.toReal_one, mul_one] at h
  rw [h, Real.coe_toNNReal _ (log_nonneg (by norm_num)), exp_neg,
    exp_log (by norm_num : (0:ℝ) < 2), ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num [div_eq_mul_inv]

/-- Every deterministic infinite sequence of distinct charts contains
an occupied chart, almost surely. -/
theorem joint_abt_planar_sequence_occupied (f : ℕ ↪ ℤ) :
    ∀ᵐ q ∂jointABTPlanarLaw, ∃ n, (q (f n)).1 ≠ 0 := by
  classical
  rw [ae_iff]
  apply le_antisymm _ bot_le
  apply ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (1/2 : ℝ≥0∞) < 1))
  apply Filter.Eventually.of_forall
  intro n
  let J := (Finset.range n).map f
  let A : Set (J → ABTChart (ℝ×ℝ)) := univ.pi (fun _ => abtEmptyChart)
  have am : MeasurableSet A := MeasurableSet.pi Set.countable_univ
    (fun _ _ => abt_chart_allin_measurable MeasurableSet.empty)
  have incl : {q : JointABTPlanarConfiguration | ¬ ∃ m, (q (f m)).1 ≠ 0} ⊆ J.restrict ⁻¹' A := by
    intro q h
    change ¬ ∃ m, (q (f m)).1 ≠ 0 at h
    apply Set.mem_univ_pi.mpr
    intro j
    obtain ⟨m,_,e⟩ := Finset.mem_map.mp j.property
    apply (abt_empty_chart_iff _).mpr
    change (q (j:ℤ)).1 = 0
    rw [← e]
    exact Classical.byContradiction (fun hm => h ⟨m,hm⟩)
  refine (measure_mono incl).trans_eq ?_
  rw [← Measure.map_apply (Finset.measurable_restrict J) am,
    joint_abt_planar_law_restrict, Measure.pi_pi]
  simp [abt_empty_chart_probability,J,A]

/-- The occupied dyadic rate charts are unbounded in both directions. -/
theorem joint_abt_planar_occupied_both_sides :
    ∀ᵐ q ∂jointABTPlanarLaw, ∀ m : ℤ,
      (∃ k ≥ m, (q k).1 ≠ 0) ∧ (∃ k ≤ m, (q k).1 ≠ 0) := by
  apply ae_all_iff.mpr
  intro m
  let f : ℕ ↪ ℤ := ⟨fun n => m+(n:ℤ), by intro a b h; change m+(a:ℤ) = m+(b:ℤ) at h; omega⟩
  let g : ℕ ↪ ℤ := ⟨fun n => m-(n:ℤ), by intro a b h; change m-(a:ℤ) = m-(b:ℤ) at h; omega⟩
  filter_upwards [joint_abt_planar_sequence_occupied f,
    joint_abt_planar_sequence_occupied g] with q hf hg
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨⟨f a, by change m ≤ m+(a:ℤ); omega, ha⟩,
    ⟨g b, by change m-(b:ℤ) ≤ m; omega, hb⟩⟩

/-- Translating occupied chart indices into strict rate bounds. -/
theorem joint_abt_planar_rates_both_sides_of_support
    (support : ∀ᵐ q ∂jointABTPlanarLaw, ∀ (k : ℤ) i,
      (q k).2 i ∈ jointABTDyadicPlane k) :
    ∀ᵐ q ∂jointABTPlanarLaw, ∀ c : ℝ, 0<c →
      (∃ (k : ℤ) (i : Fin (q k).1), c < ((q k).2 i).1) ∧
      (∃ (k : ℤ) (i : Fin (q k).1), ((q k).2 i).1 < c) := by
  filter_upwards [support,joint_abt_planar_occupied_both_sides] with q hs ho
  intro c cp
  have hc : c ∈ ⋃ k : ℤ, jointABTDyadicRate k := by
    rw [joint_abt_dyadic_rate_union]
    exact cp
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hc
  change (2:ℝ)^m < c ∧ c ≤ (2:ℝ)^(m+1) at hm
  obtain ⟨k,hk,hkn⟩ := (ho (m+1)).1
  obtain ⟨l,hl,hln⟩ := (ho (m-1)).2
  let i : Fin (q k).1 := ⟨0,Nat.pos_of_ne_zero hkn⟩
  let j : Fin (q l).1 := ⟨0,Nat.pos_of_ne_zero hln⟩
  have hi : (2:ℝ)^k < ((q k).2 i).1 := (hs k i).1
  have hj : ((q l).2 j).1 ≤ (2:ℝ)^(l+1) := (hs l j).2
  have e : l+1 ≤ m := by omega
  exact ⟨⟨k,i, (hm.2.trans (zpow_le_zpow_right₀ (by norm_num) hk)).trans_lt hi⟩,
    ⟨l,j, (hj.trans (zpow_le_zpow_right₀ (by norm_num) e)).trans_lt hm.1⟩⟩

end
end Erdos708
