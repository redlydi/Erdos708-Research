import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Data.Int.SuccPred

namespace Erdos708
open MeasureTheory Set
open scoped ENNReal
noncomputable section

/-- A measurable countable search, totalized by a sentinel when there is
no witness. -/
def jointABTSearch {Ω : Type*} (P : Ω → ℕ → Prop) (ω : Ω) : ℕ := by
  classical
  exact if h : ∃ j, P ω j then Nat.find h else 0

theorem joint_abt_search_spec {Ω : Type*} (P : Ω → ℕ → Prop) (ω : Ω)
    (h : ∃ j, P ω j) : P ω (jointABTSearch P ω) := by
  classical
  rw [jointABTSearch,dif_pos h]
  exact Nat.find_spec h

theorem joint_abt_search_measurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Ω → ℕ → Prop) (Pm : ∀ j, MeasurableSet {ω | P ω j}) :
    Measurable (jointABTSearch P) := by
  classical
  have E : MeasurableSet {ω | ∃ j, P ω j} := by
    rw [show {ω | ∃ j, P ω j} = ⋃ j, {ω | P ω j} by ext ω; simp]
    exact MeasurableSet.iUnion Pm
  let Q : Ω → ℕ → Prop := fun ω j => P ω j ∨ (¬ ∃ j, P ω j) ∧ j = 0
  have q (ω : Ω) : ∃ j, Q ω j := by
    by_cases h : ∃ j, P ω j
    · obtain ⟨j,hj⟩ := h
      exact ⟨j,Or.inl hj⟩
    · exact ⟨0,Or.inr ⟨h,rfl⟩⟩
  have qm (j : ℕ) : MeasurableSet {ω | Q ω j} :=
    (Pm j).union (E.compl.inter (by
      change MeasurableSet ({ω : Ω | j = 0})
      by_cases hj : j=0
      · rw [show ({ω : Ω | j=0}) = univ by ext; simp [hj]]; exact MeasurableSet.univ
      · rw [show ({ω : Ω | j=0}) = ∅ by ext; simp [hj]]; exact MeasurableSet.empty))
  convert measurable_find q qm using 1
  funext ω
  by_cases h : ∃ j, P ω j
  · rw [jointABTSearch,dif_pos h]
    apply le_antisymm
    · exact Nat.find_min' h ((Nat.find_spec (q ω)).resolve_right (fun k => k.1 h))
    · exact Nat.find_min' (q ω) (Or.inl (Nat.find_spec h))
  · rw [jointABTSearch,dif_neg h]
    exact (Nat.eq_zero_of_le_zero (Nat.find_min' (q ω) (Or.inr ⟨h,rfl⟩))).symm

/-- Every coordinate of a point with a measurably selected natural index
is measurable; the target need not have a discrete measurable space. -/
theorem joint_abt_selected_point_measurable {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] (p : ℕ → Ω → α)
    (pm : ∀ j, Measurable (p j)) (k : Ω → ℕ) (km : Measurable k) :
    Measurable (fun ω => p (k ω) ω) := by
  have H : Measurable (Function.uncurry (fun (ω : Ω) j => p j ω)) := measurable_from_prod_countable pm
  exact H.comp (measurable_id.prodMk km)

/-- Select the maximum-rate active point in a bounded rate band, when occupied.
A minimum selection uses the same predicate with the negated rate. -/
def jointABTRateMaximum {Ω : Type*} (r : ℕ → Ω → ℝ)
    (A : Ω → ℕ → Prop) (ω : Ω) (j : ℕ) : Prop :=
  A ω j ∧ ∀ k, A ω k → r k ω ≤ r j ω

theorem joint_abt_rate_maximum_measurable {Ω : Type*} [MeasurableSpace Ω]
    (r : ℕ → Ω → ℝ) (rm : ∀ j, Measurable (r j))
    (A : Ω → ℕ → Prop) (Am : ∀ j, MeasurableSet {ω | A ω j}) (j : ℕ) :
    MeasurableSet {ω | jointABTRateMaximum r A ω j} := by
  unfold jointABTRateMaximum
  apply (Am j).inter
  change MeasurableSet {ω | ∀ k, A ω k → r k ω ≤ r j ω}
  rw [show {ω | ∀ k, A ω k → r k ω ≤ r j ω} =
    ⋂ k, ({ω | A ω k}ᶜ ∪ {ω | r k ω ≤ r j ω}) by ext ω; simp [imp_iff_not_or]]
  exact MeasurableSet.iInter fun k => (Am k).compl.union (measurableSet_le (rm k) (rm j))

theorem joint_abt_rate_maximum_exists {Ω : Type*} (r : ℕ → Ω → ℝ)
    (A : Ω → ℕ → Prop) (ω : Ω) (finite : {j | A ω j}.Finite)
    (ne : ∃ j, A ω j) : ∃ j, jointABTRateMaximum r A ω j := by
  classical
  let S := finite.toFinset
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image S (fun k => r k ω)
    (by obtain ⟨k,hk⟩ := ne; exact ⟨k,by simpa [S] using hk⟩)
  exact ⟨j,by simpa [S] using hj,fun k hk => hmax k (by simpa [S] using hk)⟩

theorem joint_abt_rate_maximum_unique {Ω : Type*} (r : ℕ → Ω → ℝ)
    (A : Ω → ℕ → Prop) (ω : Ω)
    (tie : ∀ j k, A ω j → A ω k → r j ω = r k ω → j = k)
    (j k : ℕ) (hj : jointABTRateMaximum r A ω j) (hk : jointABTRateMaximum r A ω k) :
    j = k :=
  tie j k hj.1 hk.1 (le_antisymm (hk.2 j hj.1) (hj.2 k hk.1))

/-- The selected first point above a measurable threshold, restricted to an
occupied finite compact band. The returned coordinate is measurable even
off the finite/nonempty event. -/
def jointABTFirstAbove {Ω : Type*} (r : ℕ → Ω → ℝ) (active : Ω → ℕ → Prop)
    (a b : Ω → ℝ) : Ω → ℕ :=
  jointABTSearch (jointABTRateMaximum (fun k ω => -r k ω)
    (fun ω k => active ω k ∧ a ω < r k ω ∧ r k ω ≤ b ω))

theorem joint_abt_first_above_measurable {Ω : Type*} [MeasurableSpace Ω]
    (r : ℕ → Ω → ℝ) (rm : ∀ j, Measurable (r j))
    (active : Ω → ℕ → Prop) (Act : ∀ j, MeasurableSet {ω | active ω j})
    (a b : Ω → ℝ) (am : Measurable a) (bm : Measurable b) :
    Measurable (jointABTFirstAbove r active a b) := by
  apply joint_abt_search_measurable
  apply joint_abt_rate_maximum_measurable _ (fun j => (rm j).neg)
  exact fun j => (Act j).inter ((measurableSet_lt am (rm j)).inter
    (measurableSet_le (rm j) bm))

theorem joint_abt_first_above_spec {Ω : Type*} (r : ℕ → Ω → ℝ)
    (active : Ω → ℕ → Prop) (a b : Ω → ℝ) (ω : Ω)
    (finite : {j | active ω j ∧ a ω < r j ω ∧ r j ω ≤ b ω}.Finite)
    (ne : ∃ j, active ω j ∧ a ω < r j ω ∧ r j ω ≤ b ω) :
    let j := jointABTFirstAbove r active a b ω
    active ω j ∧ a ω < r j ω ∧ r j ω ≤ b ω ∧
      ∀ k, active ω k → a ω < r k ω → r k ω ≤ b ω → r j ω ≤ r k ω := by
  let A := fun ω k => active ω k ∧ a ω < r k ω ∧ r k ω ≤ b ω
  have h := joint_abt_search_spec (jointABTRateMaximum (fun k ω => -r k ω) A) ω
    (joint_abt_rate_maximum_exists _ A ω finite ne)
  refine ⟨h.1.1,h.1.2.1,h.1.2.2,fun k hk ka kb => ?_⟩
  exact neg_le_neg_iff.mp (h.2 k ⟨hk,ka,kb⟩)

/-- Cumulative mark load of the descending-rate chain. Defined on arbitrary
raw configurations, with real-valued positions on the finite-tail event. -/
def jointABTCumulativeENN {Ω : Type*} (y : ℤ → Ω → ℝ) (i : ℤ) (ω : Ω) : ℝ≥0∞ :=
  ∑' j : ℤ, if j ≤ i then ENNReal.ofReal (y j ω) else 0

def jointABTCumulative {Ω : Type*} (y : ℤ → Ω → ℝ) (i : ℤ) (ω : Ω) : ℝ :=
  (jointABTCumulativeENN y i ω).toReal

theorem joint_abt_cumulative_measurable {Ω : Type*} [MeasurableSpace Ω]
    (y : ℤ → Ω → ℝ) (ym : ∀ j, Measurable (y j)) (i : ℤ) :
    Measurable (jointABTCumulative y i) :=
  (Measurable.ennreal_tsum (fun j => by
    by_cases h : j ≤ i
    · simp only [h,if_true]; exact (ym j).ennreal_ofReal
    · simp only [h,if_false]; exact measurable_const)).ennreal_toReal

theorem joint_abt_cumulative_enn_step {Ω : Type*}
    (y : ℤ → Ω → ℝ) (ω : Ω) (i : ℤ) :
    jointABTCumulativeENN y (i+1) ω =
      jointABTCumulativeENN y i ω + ENNReal.ofReal (y (i+1) ω) := by
  classical
  have h (j : ℤ) : (if j ≤ i+1 then ENNReal.ofReal (y j ω) else 0) =
      (if j ≤ i then ENNReal.ofReal (y j ω) else 0) +
        (if j = i+1 then ENNReal.ofReal (y (i+1) ω) else 0) := by
    by_cases h1 : j ≤ i
    · have h2 : j ≤ i+1 := by omega
      have h3 : j ≠ i+1 := by omega
      simp [h1,h2,h3]
    · by_cases h2 : j ≤ i+1
      · have h3 : j = i+1 := by omega
        simp [h1,h2,h3]
      · have h3 : j ≠ i+1 := by omega
        simp [h1,h2,h3]
  unfold jointABTCumulativeENN
  simp_rw [h]
  rw [ENNReal.tsum_add]
  congr 1
  rw [tsum_eq_single (i+1)]
  · simp
  · intro j hj
    simp [hj]

/-- At every finite-tail configuration the consecutive spacing is exactly
the next planar mark. -/
theorem joint_abt_cumulative_spacing {Ω : Type*}
    (y : ℤ → Ω → ℝ) (ω : Ω) (i : ℤ)
    (finite : jointABTCumulativeENN y i ω ≠ ⊤) (yp : 0 ≤ y (i+1) ω) :
    jointABTCumulative y (i+1) ω - jointABTCumulative y i ω = y (i+1) ω := by
  unfold jointABTCumulative
  rw [joint_abt_cumulative_enn_step,ENNReal.toReal_add finite ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal yp]
  ring


/-- The immediate rate below a cut, potentially searched over infinitely
many occupied local bands. -/
def jointABTBelow {Ω : Type*} (r : ℕ → Ω → ℝ)
    (active : Ω → ℕ → Prop) (a : Ω → ℝ) : Ω → ℕ :=
  jointABTSearch (jointABTRateMaximum r (fun ω j => active ω j ∧ r j ω < a ω))

theorem joint_abt_below_measurable {Ω : Type*} [MeasurableSpace Ω]
    (r : ℕ → Ω → ℝ) (rm : ∀ j, Measurable (r j))
    (active : Ω → ℕ → Prop) (Act : ∀ j, MeasurableSet {ω | active ω j})
    (a : Ω → ℝ) (am : Measurable a) : Measurable (jointABTBelow r active a) := by
  apply joint_abt_search_measurable
  apply joint_abt_rate_maximum_measurable r rm
  exact fun j => (Act j).inter (measurableSet_lt (rm j) am)

theorem joint_abt_below_spec {Ω : Type*} (r : ℕ → Ω → ℝ)
    (active : Ω → ℕ → Prop) (a : Ω → ℝ) (ω : Ω)
    (localFinite : ∀ u v : ℝ, {j | active ω j ∧ u ≤ r j ω ∧ r j ω ≤ v}.Finite)
    (ne : ∃ j, active ω j ∧ r j ω < a ω) :
    let j := jointABTBelow r active a ω
    active ω j ∧ r j ω < a ω ∧ ∀ k, active ω k → r k ω < a ω → r k ω ≤ r j ω := by
  obtain ⟨start,hs,hsa⟩ := ne
  let A := fun ω' k => active ω' k ∧ r start ω ≤ r k ω' ∧ r k ω' < a ω'
  have fi : {k | A ω k}.Finite :=
    (localFinite (r start ω) (a ω)).subset (fun _ hk => ⟨hk.1,hk.2.1,hk.2.2.le⟩)
  obtain ⟨j,hj,hmax⟩ := joint_abt_rate_maximum_exists r A ω fi
    ⟨start,hs,le_rfl,hsa⟩
  let B := fun ω' k => active ω' k ∧ r k ω' < a ω'
  have hB : jointABTRateMaximum r B ω j := by
    refine ⟨⟨hj.1,hj.2.2⟩,fun k hk => ?_⟩
    by_cases h : r start ω ≤ r k ω
    · exact hmax k ⟨hk.1,h,hk.2⟩
    · exact (le_of_not_ge h).trans hj.2.1
  have H := joint_abt_search_spec (jointABTRateMaximum r B) ω ⟨j,hB⟩
  exact ⟨H.1.1,H.1.2,fun k ha hk => H.2 k ⟨ha,hk⟩⟩

/-- The immediate rate above a cut, obtained by reversing rate order. -/
def jointABTAbove {Ω : Type*} (r : ℕ → Ω → ℝ)
    (active : Ω → ℕ → Prop) (a : Ω → ℝ) : Ω → ℕ :=
  jointABTBelow (fun j ω => -r j ω) active (fun ω => -a ω)

theorem joint_abt_above_measurable {Ω : Type*} [MeasurableSpace Ω]
    (r : ℕ → Ω → ℝ) (rm : ∀ j, Measurable (r j))
    (active : Ω → ℕ → Prop) (Act : ∀ j, MeasurableSet {ω | active ω j})
    (a : Ω → ℝ) (am : Measurable a) : Measurable (jointABTAbove r active a) :=
  joint_abt_below_measurable _ (fun j => (rm j).neg) active Act _ am.neg

theorem joint_abt_above_spec {Ω : Type*} (r : ℕ → Ω → ℝ)
    (active : Ω → ℕ → Prop) (a : Ω → ℝ) (ω : Ω)
    (localFinite : ∀ u v : ℝ, {j | active ω j ∧ u ≤ r j ω ∧ r j ω ≤ v}.Finite)
    (ne : ∃ j, active ω j ∧ a ω < r j ω) :
    let j := jointABTAbove r active a ω
    active ω j ∧ a ω < r j ω ∧ ∀ k, active ω k → a ω < r k ω → r j ω ≤ r k ω := by
  have fi (u v : ℝ) : {j | active ω j ∧ u ≤ -r j ω ∧ -r j ω ≤ v}.Finite :=
    (localFinite (-v) (-u)).subset (fun _ hk => ⟨hk.1,by linarith [hk.2.2],by linarith [hk.2.1]⟩)
  have H := joint_abt_below_spec (fun j ω => -r j ω) active (fun ω => -a ω)
    ω fi (ne.imp fun j hj => ⟨hj.1,neg_lt_neg hj.2⟩)
  exact ⟨H.1,neg_lt_neg_iff.mp H.2.1,fun k hk h => neg_le_neg_iff.mp (H.2.2 k hk (neg_lt_neg h))⟩

/-- Positive indices step down in rate from the last rate below one. -/
def jointABTDescend {Ω : Type*} (r : ℕ → Ω → ℝ) (active : Ω → ℕ → Prop) : ℕ → Ω → ℕ
  | 0 => jointABTBelow r active (fun _ => 1)
  | j+1 => jointABTBelow r active (fun ω => r (jointABTDescend r active j ω) ω)

/-- Negative indices start just above one and step up in rate. -/
def jointABTAscend {Ω : Type*} (r : ℕ → Ω → ℝ) (active : Ω → ℕ → Prop) : ℕ → Ω → ℕ
  | 0 => jointABTAbove r active (fun _ => 1)
  | j+1 => jointABTAbove r active (fun ω => r (jointABTAscend r active j ω) ω)

def jointABTIndex {Ω : Type*} (r : ℕ → Ω → ℝ) (active : Ω → ℕ → Prop) : ℤ → Ω → ℕ
  | .ofNat n => jointABTDescend r active n
  | .negSucc n => jointABTAscend r active n

theorem joint_abt_descend_measurable {Ω : Type*} [MeasurableSpace Ω]
    (r : ℕ → Ω → ℝ) (rm : ∀ j, Measurable (r j))
    (active : Ω → ℕ → Prop) (Act : ∀ j, MeasurableSet {ω | active ω j})
    (j : ℕ) : Measurable (jointABTDescend r active j) := by
  induction j with
  | zero => exact joint_abt_below_measurable r rm active Act _ measurable_const
  | succ j ih =>
    exact joint_abt_below_measurable r rm active Act _
      (joint_abt_selected_point_measurable r rm _ ih)

theorem joint_abt_ascend_measurable {Ω : Type*} [MeasurableSpace Ω]
    (r : ℕ → Ω → ℝ) (rm : ∀ j, Measurable (r j))
    (active : Ω → ℕ → Prop) (Act : ∀ j, MeasurableSet {ω | active ω j})
    (j : ℕ) : Measurable (jointABTAscend r active j) := by
  induction j with
  | zero => exact joint_abt_above_measurable r rm active Act _ measurable_const
  | succ j ih =>
    exact joint_abt_above_measurable r rm active Act _
      (joint_abt_selected_point_measurable r rm _ ih)

theorem joint_abt_index_measurable {Ω : Type*} [MeasurableSpace Ω]
    (r : ℕ → Ω → ℝ) (rm : ∀ j, Measurable (r j))
    (active : Ω → ℕ → Prop) (Act : ∀ j, MeasurableSet {ω | active ω j})
    (i : ℤ) : Measurable (jointABTIndex r active i) := by
  cases i with
  | ofNat j => exact joint_abt_descend_measurable r rm active Act j
  | negSucc j => exact joint_abt_ascend_measurable r rm active Act j


/-- The selected descending stream is active, strictly decreasing, and
its next rate is maximal among all active rates below the current one. -/
theorem joint_abt_descend_exact {Ω : Type*} (r : ℕ → Ω → ℝ)
    (active : Ω → ℕ → Prop) (ω : Ω)
    (finite : ∀ u v : ℝ, {j | active ω j ∧ u ≤ r j ω ∧ r j ω ≤ v}.Finite)
    (low : ∀ q : ℝ, ∃ j, active ω j ∧ r j ω < q) :
    ∀ n : ℕ, let j := jointABTDescend r active n ω
      let q := match n with
        | 0 => 1
        | m+1 => r (jointABTDescend r active m ω) ω
      active ω j ∧ r j ω < q ∧ ∀ k, active ω k → r k ω < q → r k ω ≤ r j ω := by
  intro n
  cases n with
  | zero => exact joint_abt_below_spec r active (fun _ => 1) ω finite (low 1)
  | succ n =>
    exact joint_abt_below_spec r active (fun ω' => r (jointABTDescend r active n ω') ω')
      ω finite (low _)

/-- The selected ascending stream has the reverse exactness. -/
theorem joint_abt_ascend_exact {Ω : Type*} (r : ℕ → Ω → ℝ)
    (active : Ω → ℕ → Prop) (ω : Ω)
    (finite : ∀ u v : ℝ, {j | active ω j ∧ u ≤ r j ω ∧ r j ω ≤ v}.Finite)
    (high : ∀ q : ℝ, ∃ j, active ω j ∧ q < r j ω) :
    ∀ n : ℕ, let j := jointABTAscend r active n ω
      let q := match n with
        | 0 => 1
        | m+1 => r (jointABTAscend r active m ω) ω
      active ω j ∧ q < r j ω ∧ ∀ k, active ω k → q < r k ω → r j ω ≤ r k ω := by
  intro n
  cases n with
  | zero => exact joint_abt_above_spec r active (fun _ => 1) ω finite (high 1)
  | succ n =>
    exact joint_abt_above_spec r active (fun ω' => r (jointABTAscend r active n ω') ω')
      ω finite (high _)

theorem joint_abt_index_strict_anti {Ω : Type*} (r : ℕ → Ω → ℝ)
    (active : Ω → ℕ → Prop) (ω : Ω)
    (finite : ∀ u v : ℝ, {j | active ω j ∧ u ≤ r j ω ∧ r j ω ≤ v}.Finite)
    (low : ∀ q : ℝ, ∃ j, active ω j ∧ r j ω < q)
    (high : ∀ q : ℝ, ∃ j, active ω j ∧ q < r j ω) :
    StrictAnti (fun i : ℤ => r (jointABTIndex r active i ω) ω) := by
  have d := joint_abt_descend_exact r active ω finite low
  have u := joint_abt_ascend_exact r active ω finite high
  apply strictAnti_int_of_succ_lt
  intro i
  cases i with
  | ofNat n => exact (d (n+1)).2.1
  | negSucc n =>
    cases n with
    | zero => exact (d 0).2.1.trans (u 0).2.1
    | succ n =>
      have he : Int.negSucc (n+1)+1 = Int.negSucc n := by omega
      rw [he]
      exact (u (n+1)).2.1

theorem joint_abt_index_active {Ω : Type*} (r : ℕ → Ω → ℝ)
    (active : Ω → ℕ → Prop) (ω : Ω)
    (finite : ∀ u v : ℝ, {j | active ω j ∧ u ≤ r j ω ∧ r j ω ≤ v}.Finite)
    (low : ∀ q : ℝ, ∃ j, active ω j ∧ r j ω < q)
    (high : ∀ q : ℝ, ∃ j, active ω j ∧ q < r j ω)
    (i : ℤ) : active ω (jointABTIndex r active i ω) := by
  cases i with
  | ofNat n => exact (joint_abt_descend_exact r active ω finite low n).1
  | negSucc n => exact (joint_abt_ascend_exact r active ω finite high n).1

private theorem joint_abt_decreasing_cofinal
    (r : ℕ → ℝ) (active : ℕ → Prop)
    (finite : ∀ u v : ℝ, {j | active j ∧ u ≤ r j ∧ r j ≤ v}.Finite)
    (seq : ℕ → ℕ) (act : ∀ n, active (seq n))
    (anti : StrictAnti (fun n => r (seq n))) (q : ℝ) :
    ∃ n, r (seq n) ≤ q := by
  by_contra! h
  have inj : Function.Injective seq := fun i j he => anti.injective (congrArg r he)
  have f : (Set.range seq).Finite := (finite q (r (seq 0))).subset (by
    rintro _ ⟨n,rfl⟩
    exact ⟨act n,(h n).le,anti.antitone (Nat.zero_le n)⟩)
  exact (Set.infinite_range_of_injective inj) f

private theorem joint_abt_decreasing_cover
    (r : ℕ → ℝ) (active : ℕ → Prop)
    (finite : ∀ u v : ℝ, {j | active j ∧ u ≤ r j ∧ r j ≤ v}.Finite)
    (tie : ∀ j k, active j → active k → r j = r k → j = k)
    (seq : ℕ → ℕ) (act : ∀ n, active (seq n))
    (anti : StrictAnti (fun n => r (seq n))) (cut : ℝ)
    (head : ∀ k, active k → r k < cut → r k ≤ r (seq 0))
    (next : ∀ n k, active k → r k < r (seq n) → r k ≤ r (seq (n+1)))
    (k : ℕ) (hk : active k) (kc : r k < cut) :
    ∃ n, seq n = k := by
  classical
  have E := joint_abt_decreasing_cofinal r active finite seq act anti (r k)
  let n := Nat.find E
  have h := Nat.find_spec E
  have hu : r k ≤ r (seq n) := by
    cases hn : n with
    | zero => exact head k hk kc
    | succ m =>
      have hm : r k < r (seq m) := by
        apply lt_of_not_ge
        exact Nat.find_min E (show m < n by omega)
      exact next m k hk hm
  exact ⟨n,tie _ _ (act n) hk (le_antisymm h hu)⟩

/-- At every locally finite two-sided configuration of distinct log-rates
with no point exactly at the anchor, the measurable index enumerates every
active label, in strict descending order. -/
theorem joint_abt_index_range {Ω : Type*} (r : ℕ → Ω → ℝ)
    (active : Ω → ℕ → Prop) (ω : Ω)
    (finite : ∀ u v : ℝ, {j | active ω j ∧ u ≤ r j ω ∧ r j ω ≤ v}.Finite)
    (low : ∀ q : ℝ, ∃ j, active ω j ∧ r j ω < q)
    (high : ∀ q : ℝ, ∃ j, active ω j ∧ q < r j ω)
    (tie : ∀ j k, active ω j → active ω k → r j ω = r k ω → j = k)
    (anchor : ∀ j, active ω j → r j ω ≠ 1) :
    Set.range (fun i : ℤ => jointABTIndex r active i ω) = {j | active ω j} := by
  have d := joint_abt_descend_exact r active ω finite low
  have u := joint_abt_ascend_exact r active ω finite high
  ext j
  constructor
  · rintro ⟨i,rfl⟩
    exact joint_abt_index_active r active ω finite low high i
  · intro hj
    rcases lt_or_gt_of_ne (anchor j hj) with h | h
    · obtain ⟨n,hn⟩ := joint_abt_decreasing_cover (fun k => r k ω) (active ω) finite tie
        (fun n => jointABTDescend r active n ω) (fun n => (d n).1)
        (strictAnti_nat_of_succ_lt (fun n => (d (n+1)).2.1)) 1 (d 0).2.2
        (fun n => (d (n+1)).2.2) j hj h
      exact ⟨Int.ofNat n,hn⟩
    · have fi (a b : ℝ) : {k | active ω k ∧ a ≤ -r k ω ∧ -r k ω ≤ b}.Finite :=
        (finite (-b) (-a)).subset (fun _ hk => ⟨hk.1,by linarith [hk.2.2],by linarith [hk.2.1]⟩)
      obtain ⟨n,hn⟩ := joint_abt_decreasing_cover (fun k => -r k ω) (active ω) fi
        (fun k l hk hl e => tie k l hk hl (neg_injective e))
        (fun n => jointABTAscend r active n ω) (fun n => (u n).1)
        (strictAnti_nat_of_succ_lt (fun n => neg_lt_neg ((u (n+1)).2.1))) (-1)
        (fun k hk h => neg_le_neg ((u 0).2.2 k hk (neg_lt_neg_iff.mp h)))
        (fun n k hk h => neg_le_neg ((u (n+1)).2.2 k hk (neg_lt_neg_iff.mp h)))
        j hj (neg_lt_neg h)
      exact ⟨Int.negSucc n,hn⟩


theorem joint_abt_cumulative_strict_mono {Ω : Type*}
    (y : ℤ → Ω → ℝ) (ω : Ω)
    (finite : ∀ i, jointABTCumulativeENN y i ω ≠ ⊤)
    (pos : ∀ i, 0 < y i ω) :
    StrictMono (fun i => jointABTCumulative y i ω) := by
  apply strictMono_int_of_lt_succ
  intro i
  have H := joint_abt_cumulative_spacing y ω i (finite i) (pos (i+1)).le
  linarith [pos (i+1)]

/-- Reindex the cumulative mark sum as a rate-tail sum over the actual
raw labels. In particular there is no duplicate or skipped summand. -/
theorem joint_abt_rate_tail_reindex (active : ℕ → Prop) (r m : ℕ → ℝ)
    (idx : ℤ → ℕ) (cover : Set.range idx = {j | active j})
    (ord : StrictAnti (fun i => r (idx i))) (i : ℤ) :
    jointABTCumulativeENN (Ω := Unit) (fun j _ => m (idx j)) i () =
      ∑' k : {j // active j}, if r (idx i) ≤ r k.val then ENNReal.ofReal (m k.val) else 0 := by
  classical
  have act (j : ℤ) : active (idx j) := by
    change idx j ∈ {j | active j}
    rw [← cover]
    exact ⟨j,rfl⟩
  let e : ℤ ≃ {j // active j} := Equiv.ofBijective
      (fun j => ⟨idx j,act j⟩)
      ⟨fun j k h => ord.injective (congrArg (fun z : {j // active j} => r z.val) h),
        fun z => by
          have hz : z.val ∈ Set.range idx := by rw [cover]; exact z.property
          obtain ⟨j,hj⟩ := hz
          exact ⟨j,Subtype.ext hj⟩⟩
  rw [← Equiv.tsum_eq e]
  unfold jointABTCumulativeENN
  apply tsum_congr
  intro j
  change (if j ≤ i then ENNReal.ofReal (m (idx j)) else 0) =
    (if r (idx i) ≤ r (idx j) then ENNReal.ofReal (m (idx j)) else 0)
  by_cases h : j ≤ i
  · rw [if_pos h,if_pos (ord.le_iff_le.mpr h)]
  · rw [if_neg h,if_neg (fun h' => h (ord.le_iff_le.mp h'))]


/-- The left position of the spacing associated to index i is X_(i−1),
the sum of marks strictly above rate w_i. -/
theorem joint_abt_rate_tail_strict_reindex (active : ℕ → Prop) (r m : ℕ → ℝ)
    (idx : ℤ → ℕ) (cover : Set.range idx = {j | active j})
    (ord : StrictAnti (fun i => r (idx i))) (i : ℤ) :
    jointABTCumulativeENN (Ω := Unit) (fun j _ => m (idx j)) (i-1) () =
      ∑' k : {j // active j}, if r (idx i) < r k.val then ENNReal.ofReal (m k.val) else 0 := by
  rw [joint_abt_rate_tail_reindex active r m idx cover ord]
  apply tsum_congr
  intro k
  have kin : k.val ∈ Set.range idx := by rw [cover]; exact k.property
  obtain ⟨j,hj⟩ := kin
  have h : r (idx (i-1)) ≤ r k.val ↔ r (idx i) < r k.val := by
    rw [← hj,ord.le_iff_le,ord.lt_iff_lt]
    omega
  by_cases hh : r (idx (i-1)) ≤ r k.val
  · rw [if_pos hh,if_pos (h.mp hh)]
  · rw [if_neg hh,if_neg (fun h' => hh (h.mpr h'))]

/-- A strictly decreasing selected rate tuple is consecutive exactly when
no unselected active rate lies strictly between its last and first rates.
The interval condition excludes the tuple itself (the selected labels). -/
theorem joint_abt_consecutive_iff_no_residual
    (active : ℕ → Prop) (r : ℕ → ℝ)
    (idx : ℤ → ℕ) (cover : Set.range idx = {j | active j})
    (ord : StrictAnti (fun i => r (idx i))) (k : ℕ)
    (s : Fin (k+1) → ℕ) (sa : ∀ j, active (s j))
    (so : StrictAnti (fun j => r (s j))) :
    (∃ start : ℤ, ∀ j : Fin (k+1), idx (start + (j.val:ℤ)) = s j) ↔
      ∀ p : ℕ, active p → r (s (Fin.last k)) < r p → r p < r (s 0) →
        p ∈ Set.range s := by
  classical
  constructor
  · rintro ⟨start,hs⟩ p hp hl hr
    have pin : p ∈ Set.range idx := by rw [cover]; exact hp
    obtain ⟨j,hj⟩ := pin
    rw [← hj,← hs (Fin.last k)] at hl
    rw [← hj,← hs 0] at hr
    have jl := ord.lt_iff_lt.mp hl
    have jr := ord.lt_iff_lt.mp hr
    have e : j = start + (((j-start).toNat : ℕ):ℤ) := by
      change start + (0:ℕ) < j at jr
      omega
    let l : Fin (k+1) := ⟨(j-start).toNat,by
      change j < start + (k:ℤ) at jl
      omega⟩
    exact ⟨l,(hs l).symm.trans (by change idx (start+((j-start).toNat:ℤ)) = p; rw [← e,hj])⟩
  · intro hn
    have occurs (a : Fin (k+1)) : ∃ t, idx t = s a := by
      change s a ∈ Set.range idx
      rw [cover]
      exact sa a
    let j (a : Fin (k+1)) : ℤ := (occurs a).choose
    have js (a : Fin (k+1)) : idx (j a) = s a := (occurs a).choose_spec
    have jm : StrictMono j := by
      intro a b hab
      apply ord.lt_iff_lt.mp
      simpa only [js] using so hab
    have adj (a b : Fin (k+1)) (h : b.val = a.val+1) : j b = j a+1 := by
      have hh : j a < j b := jm (by change a.val < b.val; omega)
      by_contra! hne
      let p := idx (j a+1)
      have pa : active p := by
        change p ∈ {p | active p}
        rw [← cover]
        exact ⟨j a+1,rfl⟩
      have pl : j a+1 < j (Fin.last k) := by
        exact (show j a+1 < j b by omega).trans_le (jm.monotone (Fin.le_last _))
      have pr : j 0 < j a+1 := (jm.monotone (Fin.zero_le a)).trans_lt (by omega)
      obtain ⟨c,hc⟩ := hn p pa
        (by rw [← js (Fin.last k)]; exact ord pl)
        (by rw [← js 0]; exact ord pr)
      have ji : j c = j a+1 := ord.injective (congrArg r ((js c).trans hc))
      have hca : a < c := jm.lt_iff_lt.mp (by omega)
      have hcb : c < b := jm.lt_iff_lt.mp (by omega)
      change a.val < c.val at hca
      change c.val < b.val at hcb
      omega
    have lin : ∀ t : ℕ, ∀ ht : t < k+1, j ⟨t,ht⟩ = j 0 + (t:ℤ) := by
      intro t
      induction t with
      | zero => intro ht; simp
      | succ t ih =>
        intro ht
        rw [adj ⟨t,by omega⟩ ⟨t+1,ht⟩ rfl,ih (by omega),Nat.cast_succ,add_assoc]
    refine ⟨j 0,fun a => ?_⟩
    rw [← lin a.val a.isLt]
    exact js a

/-- Starting at X_(i−1), the t-th following position adds exactly the
first t selected spacing marks y_i,…,y_(i+t−1). -/
theorem joint_abt_cumulative_segment (y : ℤ → ℝ) (i : ℤ) (t : ℕ)
    (finite : ∀ j, jointABTCumulativeENN (Ω := Unit) (fun l _ => y l) j () ≠ ⊤)
    (pos : ∀ j, 0 ≤ y j) :
    jointABTCumulative (Ω := Unit) (fun l _ => y l) (i-1+(t:ℤ)) () =
      jointABTCumulative (Ω := Unit) (fun l _ => y l) (i-1) () +
        ∑ h ∈ Finset.range t, y (i+(h:ℤ)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc]
    have step := joint_abt_cumulative_spacing (Ω := Unit) (fun l _ => y l) ()
      (i-1+(t:ℤ)) (finite _) (pos _)
    change jointABTCumulative (fun l (_ : Unit) => y l) (i-1+(t:ℤ)+1) () -
      jointABTCumulative (fun l (_ : Unit) => y l) (i-1+(t:ℤ)) () =
        y (i-1+(t:ℤ)+1) at step
    rw [show i-1+(t:ℤ)+1=i+(t:ℤ) by omega] at step ⊢
    linarith


/-- The selected polygon of ABT spacings yields exactly k+2 consecutive
positions. For k+1 selected points, the first position is the mark sum
strictly above the first selected rate; the position at j adds just the
first j selected marks. -/
theorem joint_abt_selected_consecutive_positions
    (active : ℕ → Prop) (r m : ℕ → ℝ)
    (idx : ℤ → ℕ) (cover : Set.range idx = {j | active j})
    (ord : StrictAnti (fun i => r (idx i))) (k : ℕ)
    (s : Fin (k+1) → ℕ) (sa : ∀ j, active (s j))
    (so : StrictAnti (fun j => r (s j)))
    (gap : ∀ p : ℕ, active p → r (s (Fin.last k)) < r p → r p < r (s 0) →
      p ∈ Set.range s)
    (finite : ∀ j, jointABTCumulativeENN (Ω := Unit) (fun l _ => m (idx l)) j () ≠ ⊤)
    (pos : ∀ j, 0 ≤ m (idx j)) :
    ∃ start : ℤ, (∀ j : Fin (k+1), idx (start+(j.val:ℤ)) = s j) ∧
      ∀ j : Fin (k+2),
        jointABTCumulative (Ω := Unit) (fun l _ => m (idx l))
            (start-1+(j.val:ℤ)) () =
          (∑' p : {j // active j}, if r (s 0) < r p.val
            then ENNReal.ofReal (m p.val) else 0).toReal +
            ∑ h : Fin j.val, m (s ⟨h.val,by omega⟩) := by
  obtain ⟨start,hs⟩ := (joint_abt_consecutive_iff_no_residual active r idx cover ord k s sa so).mpr gap
  have e0 : idx start = s 0 := by simpa using hs 0
  refine ⟨start,hs,fun j => ?_⟩
  rw [joint_abt_cumulative_segment (fun l => m (idx l)) start j.val finite pos]
  have first := joint_abt_rate_tail_strict_reindex active r m idx cover ord start
  rw [e0] at first
  change (jointABTCumulativeENN (fun l (_ : Unit) => m (idx l)) (start-1) ()).toReal +
    (∑ h ∈ Finset.range j.val, m (idx (start + (h:ℤ)))) = _
  rw [first,← Fin.sum_univ_eq_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  exact congrArg m (hs ⟨h.val,by omega⟩)

end
end Erdos708
