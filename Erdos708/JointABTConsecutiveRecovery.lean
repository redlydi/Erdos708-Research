import Mathlib.Data.Int.LeastGreatest
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.WithDensity

namespace Erdos708
open MeasureTheory Set Real Finset
open scoped ENNReal
noncomputable section

/-- On a bi-infinite ordered chain, the last point weakly below a cut is
uniquely defined. The lower chain need only approach below this cut. -/
theorem joint_abt_chain_cut (z : ℤ → ℝ) (mono : StrictMono z) (a : ℝ)
    (low : ∃ i, z i ≤ a) (high : ∃ i, a < z i) :
    ∃! i : ℤ, z i ≤ a ∧ a < z (i+1) := by
  obtain ⟨j,hj⟩ := high
  obtain ⟨i,hi,hmax⟩ := Int.exists_greatest_of_bdd (P := fun i => z i ≤ a)
    ⟨j, fun k hk => mono.le_iff_le.mp (hk.trans hj.le)⟩ low
  have hn : a < z (i+1) := by
    by_contra! h
    have := hmax _ h
    omega
  refine ⟨i,⟨hi,hn⟩,fun k hk => le_antisymm (hmax _ hk.1) ?_⟩
  by_contra! h
  have hki : k+1 ≤ i := by omega
  exact (not_lt_of_ge ((mono.monotone hki).trans hi)) hk.2

/-- Exact bracket of the finite window `(a,b]`, including windows
with no points. Dependence on endpoints uses the original half-open convention. -/
theorem joint_abt_chain_window_bracket (z : ℤ → ℝ) (mono : StrictMono z) (a b : ℝ)
    (ab : a ≤ b) (low : ∃ i, z i ≤ a) (high : ∃ i, b < z i) :
    ∃ i j : ℤ, i ≤ j ∧
      (∀ k : ℤ, (z k ≤ a ∧ a < z (k+1)) ↔ k = i) ∧
      (∀ k : ℤ, (z k ≤ b ∧ b < z (k+1)) ↔ k = j) ∧
      (∀ k : ℤ, z k ∈ Ioc a b ↔ i < k ∧ k ≤ j) := by
  obtain ⟨i,hi,iu⟩ := joint_abt_chain_cut z mono a low
    (high.imp fun k hk => ab.trans_lt hk)
  obtain ⟨j,hj,ju⟩ := joint_abt_chain_cut z mono b
    (low.imp fun k hk => hk.trans ab) high
  have ij : i ≤ j := by
    by_contra! h
    exact (not_lt_of_ge (hi.1.trans ab)) (hj.2.trans_le (mono.monotone (by omega)))
  refine ⟨i,j,ij,fun k => ⟨iu k,fun e => e.symm ▸ hi⟩,
    fun k => ⟨ju k,fun e => e.symm ▸ hj⟩, fun k => ?_⟩
  constructor
  · intro hk
    refine ⟨?_,?_⟩
    · by_contra! h
      exact (not_lt_of_ge ((mono.monotone h).trans hi.1)) hk.1
    · by_contra! h
      exact (not_lt_of_ge hk.2) (hj.2.trans_le (mono.monotone (by omega)))
  · intro hk
    exact ⟨hi.2.trans_le (mono.monotone (by omega)),(mono.monotone hk.2).trans hj.1⟩

/-- Consecutive coordinates including the nearest exterior neighbors. -/
def jointABTChainTuple (z : ℤ → ℝ) (n : ℕ) (i : ℤ) : Fin (n+2) → ℝ :=
  fun k => z (i + (k.val:ℤ))

/-- The nonnegative test passed to the consecutive-chain intensity.
The first and last coordinates are exterior; only the interior coordinates
are passed to the requested finite-window test. -/
def jointABTBracketTest (a b : ℝ) (n : ℕ) (f : (Fin n → ℝ) → ℝ≥0∞)
    (y : Fin (n+2) → ℝ) : ℝ≥0∞ :=
  if y ⟨0, by omega⟩ ≤ a ∧ a < y ⟨1,by omega⟩ ∧
      y ⟨n,by omega⟩ ≤ b ∧ b < y ⟨n+1,by omega⟩ then
    f (fun k : Fin n => y ⟨k.val+1,by omega⟩)
  else 0

theorem joint_abt_bracket_test_measurable (a b : ℝ) (n : ℕ)
    (f : (Fin n → ℝ) → ℝ≥0∞) (fm : Measurable f) :
    Measurable (jointABTBracketTest a b n f) := by
  unfold jointABTBracketTest
  apply Measurable.ite
  · exact (measurableSet_le (measurable_pi_apply _) measurable_const).inter
      ((measurableSet_lt measurable_const (measurable_pi_apply _)).inter
        ((measurableSet_le (measurable_pi_apply _) measurable_const).inter
          (measurableSet_lt measurable_const (measurable_pi_apply _))))
  · exact fm.comp (measurable_pi_iff.mpr fun k => measurable_pi_apply _)
  · exact measurable_const

/-- The sum over all consecutive chains selects exactly the one bracketed
window, or gives zero for the wrong window rank. -/
theorem joint_abt_bracket_tsum (z : ℤ → ℝ) (mono : StrictMono z) (a b : ℝ)
    (ab : a ≤ b) (low : ∃ i, z i ≤ a) (high : ∃ i, b < z i) :
    ∃ i j : ℤ, i ≤ j ∧ (∀ k : ℤ, z k ∈ Ioc a b ↔ i < k ∧ k ≤ j) ∧
      ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ≥0∞),
      (∑' k : ℤ, jointABTBracketTest a b n f (jointABTChainTuple z n k)) =
        if i+(n:ℤ)=j then f (fun l : Fin n => z (i+((l.val:ℤ)+1))) else 0 := by
  obtain ⟨i,j,ij,ai,bj,win⟩ := joint_abt_chain_window_bracket z mono a b ab low high
  refine ⟨i,j,ij,win,fun n f => ?_⟩
  rw [tsum_eq_single i]
  · have eq (k : ℤ) : (z k ≤ a ∧ a < z (k + 1) ∧ z (k + (n:ℤ)) ≤ b ∧
          b < z (k + (n:ℤ) + 1)) ↔ k = i ∧ k+(n:ℤ)=j := by
        rw [← ai k, ← bj (k+(n:ℤ))]
        tauto
    simp only [jointABTBracketTest,jointABTChainTuple,Nat.cast_ofNat,Nat.cast_zero,add_zero,Nat.cast_add,Int.ofNat_one,← add_assoc,eq,true_and]
  · intro k hk
    have hn : ¬ (z k ≤ a ∧ a < z (k + 1) ∧ z (k + (n:ℤ)) ≤ b ∧
          b < z (k + (n:ℤ) + 1)) := fun h => hk ((ai k).mp ⟨h.1,h.2.1⟩)
    simp only [jointABTBracketTest,jointABTChainTuple,Nat.cast_ofNat,Nat.cast_zero,add_zero,Nat.cast_add,Int.ofNat_one,← add_assoc,if_neg hn]

/-- Window rank-test defined by the observable consecutive configurations.
The pointwise theorem identifies this with the usual ordered window statistic. -/
def jointABTWindowTest (z : ℤ → ℝ) (a b : ℝ) (n : ℕ)
    (f : (Fin n → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' k : ℤ, jointABTBracketTest a b n f (jointABTChainTuple z n k)

/-- Tonelli identifies the expectation of the exact window test with
integration against the consecutive-tuple intensity. Thus testing the
exterior neighbors recovers the finite law without an independence claim. -/
theorem joint_abt_window_test_intensity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (z : Ω → ℤ → ℝ) (zm : ∀ i, Measurable fun ω => z ω i)
    (a b : ℝ) (n : ℕ) (f : (Fin n → ℝ) → ℝ≥0∞) (fm : Measurable f) :
    (∫⁻ ω, jointABTWindowTest (z ω) a b n f ∂μ) =
      ∫⁻ y, jointABTBracketTest a b n f y ∂
        Measure.sum (fun k : ℤ => Measure.map (fun ω => jointABTChainTuple (z ω) n k) μ) := by
  have zm' (k : ℤ) : Measurable (fun ω => jointABTChainTuple (z ω) n k) :=
    measurable_pi_iff.mpr (fun j => zm (k+(j.val:ℤ)))
  have bm := joint_abt_bracket_test_measurable a b n f fm
  unfold jointABTWindowTest
  rw [lintegral_tsum (f := fun k ω => jointABTBracketTest a b n f (jointABTChainTuple (z ω) n k)) (fun k => (bm.comp (zm' k)).aemeasurable),
    lintegral_sum_measure]
  apply tsum_congr
  intro k
  exact (lintegral_map bm (zm' k)).symm

/-- Equality of consecutive-tuple intensities therefore determines all
finite-window laws of ordered locally finite bi-infinite chains. -/
theorem joint_abt_window_test_unique {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') (x : Ω → ℤ → ℝ) (y : Ω' → ℤ → ℝ)
    (xm : ∀ i, Measurable fun ω => x ω i) (ym : ∀ i, Measurable fun ω => y ω i)
    (a b : ℝ) (n : ℕ) (f : (Fin n → ℝ) → ℝ≥0∞) (fm : Measurable f)
    (same : Measure.sum (fun k : ℤ => Measure.map (fun ω => jointABTChainTuple (x ω) n k) μ) =
      Measure.sum (fun k : ℤ => Measure.map (fun ω => jointABTChainTuple (y ω) n k) ν)) :
    (∫⁻ ω, jointABTWindowTest (x ω) a b n f ∂μ) =
      ∫⁻ ω, jointABTWindowTest (y ω) a b n f ∂ν := by
  rw [joint_abt_window_test_intensity μ x xm a b n f fm,
    joint_abt_window_test_intensity ν y ym a b n f fm,same]


theorem joint_abt_right_neighbor_lintegral (b : ℝ) (bp : 0 < b) :
    (∫⁻ r : ℝ in Ioi b, ENNReal.ofReal ((r^2)⁻¹)) = ENNReal.ofReal b⁻¹ := by
  have eq (r : ℝ) (hr : r ∈ Ioi b) : r ^ (-2:ℝ) = (r^2)⁻¹ := by
    rw [rpow_neg (by linarith [mem_Ioi.mp hr] : 0 ≤ r),rpow_two]
  have hi : IntegrableOn (fun r : ℝ => r ^ (-2:ℝ)) (Ioi b) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) bp
  have eqae : (fun r : ℝ => r ^ (-2:ℝ)) =ᵐ[volume.restrict (Ioi b)] fun r => (r^2)⁻¹ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
    exact eq r hr
  have h := integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) bp
  rw [show (-2:ℝ)+1 = -1 by norm_num,
    rpow_neg bp.le,rpow_one] at h
  norm_num at h
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.congr eqae)
    (.of_forall fun r => inv_nonneg.mpr (sq_nonneg r)),
    ← integral_congr_ae eqae,h]

/-- At parameter one, integrating the two exterior consecutive neighbors
leaves exactly the Poisson void factor `a/b`. The middle marked test
is arbitrary, including the empty-tuple test. -/
theorem joint_abt_exterior_lintegral (a b : ℝ) (ap : 0 < a) (ab : a ≤ b)
    (F : ℝ≥0∞) :
    (∫⁻ _l : ℝ in Ioc 0 a, ∫⁻ r : ℝ in Ioi b,
      F * ENNReal.ofReal ((r^2)⁻¹)) = F * ENNReal.ofReal (a/b) := by
  rw [lintegral_const_mul _ (by fun_prop),joint_abt_right_neighbor_lintegral b (ap.trans_le ab),
    setLIntegral_const,Real.volume_Ioc,sub_zero,mul_assoc,← ENNReal.ofReal_mul
      (inv_nonneg.mpr (ap.trans_le ab).le)]
  congr 2
  ring

/-- Exact Janossy density on the ordered interior of a finite window, after
integrating outside neighbors. This uses the consecutive density
`(∏ 1/yᵢ)/r²` of ABT Lemma 7.1 at parameter one. -/
theorem joint_abt_window_ordered_density (a b : ℝ) (ap : 0 < a) (ab : a ≤ b)
    (n : ℕ) (f : (Fin n → ℝ) → ℝ≥0∞) :
    (∫⁻ y : Fin n → ℝ, if StrictMono y ∧ (∀ i, y i ∈ Ioc a b) then
      (∫⁻ _l : ℝ in Ioc 0 a, ∫⁻ r : ℝ in Ioi b,
        (f y * ∏ i : Fin n, ENNReal.ofReal (y i)⁻¹) * ENNReal.ofReal ((r^2)⁻¹))
      else 0) =
    ∫⁻ y : Fin n → ℝ, if StrictMono y ∧ (∀ i, y i ∈ Ioc a b) then
      (f y * ∏ i : Fin n, ENNReal.ofReal (y i)⁻¹) * ENNReal.ofReal (a/b)
      else 0 := by
  congr 1
  funext y
  rw [joint_abt_exterior_lintegral a b ap ab]


/-- Lebesgue-product chart: first the two exterior neighbors, then the
ordered interior coordinates (the order is imposed by the density). -/
def jointABTWindowChart (n : ℕ) :
    (Fin (n+2) → ℝ) ≃ᵐ ℝ × (ℝ × (Fin n → ℝ)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) => ℝ) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)))

theorem joint_abt_window_chart_volume (n : ℕ) :
    MeasurePreserving (jointABTWindowChart n) volume volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (Fin.last n)
  have he : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) _
  exact (((MeasurePreserving.id volume).prod he).comp
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) (0 : Fin (n+2))))

theorem joint_abt_window_chart_inv (n : ℕ) (l r : ℝ) (y : Fin n → ℝ) :
    (jointABTWindowChart n).symm (l,r,y) = Fin.cons l (Fin.snoc y r) := by
  apply (jointABTWindowChart n).injective
  rw [MeasurableEquiv.apply_symm_apply]
  let z : Fin (n+2) → ℝ := Fin.cons l (Fin.snoc y r)
  change (l,r,y) = (z 0, z (Fin.last n).succ,
    fun i => z ((Fin.last n).succAbove i).succ)
  simp only [z,Fin.succAbove_last,Fin.cons_zero,Fin.cons_succ,Fin.snoc_last,Fin.snoc_castSucc]


/-- The parameter-one ABT ordered consecutive density for a chain of
`n+2` points. Its left endpoint carries no factor. -/
def jointABTConsecutiveDensity (n : ℕ) (z : Fin (n+2) → ℝ) : ℝ≥0∞ :=
  if StrictMono z ∧ 0 < z ⟨0, by omega⟩ then
    (∏ i : Fin n, ENNReal.ofReal (z ⟨i.val+1,by omega⟩)⁻¹) *
      ENNReal.ofReal ((z ⟨n+1,by omega⟩ ^ 2)⁻¹)
  else 0

private theorem joint_abt_window_full_bracket (a b l r : ℝ) (ab : a ≤ b)
    (n : ℕ) (y : Fin n → ℝ) :
    let z : Fin (n+2) → ℝ := Fin.cons l (Fin.snoc y r)
    (StrictMono z ∧ 0 < z ⟨0, by omega⟩ ∧
      z ⟨0,by omega⟩ ≤ a ∧ a < z ⟨1,by omega⟩ ∧
      z ⟨n,by omega⟩ ≤ b ∧ b < z ⟨n+1,by omega⟩) ↔
      l ∈ Ioc 0 a ∧ r ∈ Ioi b ∧ StrictMono y ∧ (∀ i, y i ∈ Ioc a b) := by
  let z : Fin (n+2) → ℝ := Fin.cons l (Fin.snoc y r)
  have e0 : z ⟨0,by omega⟩ = l := rfl
  have en : z ⟨n+1,by omega⟩ = r := by
    change z (Fin.last (n+1)) = r
    dsimp [z]
    rw [← Fin.succ_last,Fin.cons_succ,Fin.snoc_last]
  have ey (i : Fin n) : z ⟨i.val+1,by omega⟩ = y i := by
    change z i.castSucc.succ = y i
    dsimp [z]
    rw [Fin.cons_succ,Fin.snoc_castSucc]
  change (StrictMono z ∧ 0 < z ⟨0,by omega⟩ ∧ z ⟨0,by omega⟩ ≤ a ∧
      a < z ⟨1,by omega⟩ ∧ z ⟨n,by omega⟩ ≤ b ∧ b < z ⟨n+1,by omega⟩) ↔ _
  rw [e0,en]
  constructor
  · rintro ⟨sm,lp,la,al,hb,br⟩
    refine ⟨⟨lp,la⟩,br,?_ ,fun i => ?_⟩
    · intro i j ij
      rw [← ey i,← ey j]
      exact sm (by simpa using ij)
    · rw [← ey i]
      exact ⟨al.trans_le (sm.monotone (by change 1 ≤ i.val+1; omega)),(sm.monotone (by change i.val+1 ≤ n; omega)).trans hb⟩
  · rintro ⟨⟨lp,la⟩,br,sm,hy⟩
    have mid (i : Fin (n+2)) (i0 : 0 < i.val) (in' : i.val < n+1) :
        z i = y ⟨i.val-1,by omega⟩ := by
      convert ey ⟨i.val-1,by omega⟩ using 2
      apply Fin.ext
      simp only [Fin.val_mk]
      omega
    refine ⟨?_,lp,la,?_,?_,br⟩
    · intro i j ij
      have vv : i.val < j.val := ij
      by_cases i0 : i.val = 0
      · have ie : i = ⟨0,by omega⟩ := Fin.ext i0
        rw [ie,e0]
        by_cases jn : j.val = n+1
        · rw [show z j = r from (congrArg z (Fin.ext jn)).trans en]
          exact la.trans_lt (ab.trans_lt br)
        · rw [mid j (by omega) (by omega)]
          exact la.trans_lt (hy _).1
      · rw [mid i (by omega) (by omega)]
        by_cases jn : j.val = n+1
        · rw [show z j = r from (congrArg z (Fin.ext jn)).trans en]
          exact (hy _).2.trans_lt br
        · rw [mid j (by omega) (by omega)]
          exact sm (show (⟨i.val-1,by omega⟩ : Fin n) < ⟨j.val-1,by omega⟩ from by
            change i.val-1 < j.val-1
            omega)
    · by_cases nz : n=0
      · rw [show (⟨1,by omega⟩ : Fin (n+2)) = ⟨n+1,by omega⟩ from Fin.ext (show 1 = n+1 by omega),en]
        exact ab.trans_lt br
      · rw [mid ⟨1,by omega⟩ (by simp) (by simp; omega)]
        exact (hy _).1
    · by_cases nz : n=0
      · rw [show (⟨n,by omega⟩ : Fin (n+2)) = ⟨0,by omega⟩ from Fin.ext nz,e0]
        exact la.trans ab
      · rw [mid ⟨n,by omega⟩ (by simp; omega) (by simp)]
        exact (hy _).2

theorem joint_abt_window_density_chart (a b l r : ℝ) (ab : a ≤ b)
    (n : ℕ) (y : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ≥0∞) :
    let z := (jointABTWindowChart n).symm (l,r,y)
    jointABTBracketTest a b n f z * jointABTConsecutiveDensity n z =
      if l ∈ Ioc 0 a ∧ r ∈ Ioi b ∧ StrictMono y ∧ (∀ i, y i ∈ Ioc a b) then
        (f y * ∏ i : Fin n, ENNReal.ofReal (y i)⁻¹) * ENNReal.ofReal ((r^2)⁻¹)
      else 0 := by
  dsimp only
  rw [joint_abt_window_chart_inv]
  let z : Fin (n+2) → ℝ := Fin.cons l (Fin.snoc y r)
  have key := joint_abt_window_full_bracket a b l r ab n y
  have en : z ⟨n+1,by omega⟩ = r := by
    change z (Fin.last (n+1)) = r
    dsimp [z]
    rw [← Fin.succ_last,Fin.cons_succ,Fin.snoc_last]
  have ey (i : Fin n) : z ⟨i.val+1,by omega⟩ = y i := by
    change z i.castSucc.succ = y i
    dsimp [z]
    rw [Fin.cons_succ,Fin.snoc_castSucc]
  by_cases h : l ∈ Ioc 0 a ∧ r ∈ Ioi b ∧ StrictMono y ∧ ∀ i, y i ∈ Ioc a b
  · obtain ⟨h1,h2,h3,h4,h5,h6⟩ := key.mpr h
    change jointABTBracketTest a b n f z * jointABTConsecutiveDensity n z = _
    rw [jointABTBracketTest,if_pos ⟨h3,h4,h5,h6⟩,jointABTConsecutiveDensity,
      if_pos ⟨h1,h2⟩,if_pos h,en,mul_assoc]
    simp only [ey,mul_assoc]
  · change jointABTBracketTest a b n f z * jointABTConsecutiveDensity n z = _
    rw [if_neg h,jointABTBracketTest,jointABTConsecutiveDensity]
    split_ifs with h1 h2
    · exact (h (key.mp ⟨h2.1,h2.2,h1.1,h1.2.1,h1.2.2.1,h1.2.2.2⟩)).elim
    all_goals simp


private theorem joint_abt_ordered_window_measurable (a b : ℝ) (n : ℕ) :
    MeasurableSet {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioc a b} := by
  apply MeasurableSet.inter
  · change MeasurableSet {y : Fin n → ℝ | StrictMono y}
    rw [show {y : Fin n → ℝ | StrictMono y} =
        ⋂ i : Fin n, ⋂ j : Fin n, {y : Fin n → ℝ | i < j → y i < y j} by
          ext y; simp [StrictMono]]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    by_cases h : i < j
    · simpa only [h,true_implies] using measurableSet_lt
        (measurable_pi_apply i : Measurable (fun y : Fin n → ℝ => y i))
        (measurable_pi_apply j)
    · simp [h]
  · change MeasurableSet {y : Fin n → ℝ | ∀ i, y i ∈ Ioc a b}
    rw [show {y : Fin n → ℝ | ∀ i, y i ∈ Ioc a b} =
        ⋂ i : Fin n, (fun y : Fin n → ℝ => y i) ⁻¹' Ioc a b by ext y; simp]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ioc

/-- Exact finite-window law recovered from the consecutive-configuration
density. The surviving factor `a/b` is the Poisson void probability. -/
theorem joint_abt_window_from_consecutive_density (a b : ℝ) (ap : 0 < a) (ab : a ≤ b)
    (n : ℕ) (f : (Fin n → ℝ) → ℝ≥0∞) (fm : Measurable f) :
    (∫⁻ z : Fin (n+2) → ℝ,
      jointABTBracketTest a b n f z * jointABTConsecutiveDensity n z) =
    ENNReal.ofReal (a/b) *
      ∫⁻ y : Fin n → ℝ, if StrictMono y ∧ (∀ i, y i ∈ Ioc a b) then
        f y * ∏ i : Fin n, ENNReal.ofReal (y i)⁻¹ else 0 := by
  let e := jointABTWindowChart n
  let A (y : Fin n → ℝ) := if StrictMono y ∧ (∀ i, y i ∈ Ioc a b) then
    f y * ∏ i : Fin n, ENNReal.ofReal (y i)⁻¹ else 0
  let L : ℝ → ℝ≥0∞ := (Ioc 0 a).indicator (fun _ => 1)
  let R : ℝ → ℝ≥0∞ := (Ioi b).indicator (fun r => ENNReal.ofReal ((r^2)⁻¹))
  have Am : Measurable A := by
    exact Measurable.ite (joint_abt_ordered_window_measurable a b n)
      (fm.mul (Finset.measurable_prod _ fun i _ =>
        ((measurable_pi_apply i).inv).ennreal_ofReal)) measurable_const
  have Lm : Measurable L := measurable_const.indicator measurableSet_Ioc
  have Rm : Measurable R := (by fun_prop : Measurable fun r : ℝ =>
    ENNReal.ofReal ((r^2)⁻¹)).indicator measurableSet_Ioi
  have ch (q : ℝ × (ℝ × (Fin n → ℝ))) :
      jointABTBracketTest a b n f (e.symm q) * jointABTConsecutiveDensity n (e.symm q) =
      L q.1*(R q.2.1*A q.2.2) := by
    obtain ⟨l,r,y⟩ := q
    rw [joint_abt_window_density_chart a b l r ab n y f]
    by_cases h₁ : l ∈ Ioc 0 a <;> by_cases h₂ : r ∈ Ioi b <;>
      by_cases h₃ : StrictMono y ∧ ∀ i, y i ∈ Ioc a b <;>
        simp only [L,R,A,Set.indicator_apply,h₁,h₂,h₃,true_and,
          false_and, forall_const, if_pos (show Fin n → True from fun _ => trivial), if_true,if_false, one_mul,zero_mul,mul_zero] <;> ac_rfl
  have changeChart := ((joint_abt_window_chart_volume n).symm e).lintegral_comp_emb
    e.symm.measurableEmbedding
    (fun z => jointABTBracketTest a b n f z * jointABTConsecutiveDensity n z)
  rw [← changeChart]
  simp_rw [ch]
  change (∫⁻ q : ℝ × (ℝ × (Fin n → ℝ)), L q.1 * (R q.2.1 * A q.2.2)) =
    ENNReal.ofReal (a/b) * ∫⁻ y, A y
  rw [Measure.volume_eq_prod ℝ (ℝ × (Fin n → ℝ)),Measure.volume_eq_prod ℝ (Fin n → ℝ),lintegral_prod_mul (f := L) (g := fun z : ℝ × (Fin n → ℝ) => R z.1 * A z.2)
    Lm.aemeasurable ((Rm.comp measurable_fst).mul (Am.comp measurable_snd)).aemeasurable,
    lintegral_prod_mul (f := R) (g := A) Rm.aemeasurable Am.aemeasurable]
  dsimp only [L,R]
  rw [lintegral_indicator measurableSet_Ioc,lintegral_indicator measurableSet_Ioi,
    setLIntegral_one,Real.volume_Ioc,sub_zero,joint_abt_right_neighbor_lintegral b (ap.trans_le ab),
    ← mul_assoc,← ENNReal.ofReal_mul ap.le,div_eq_mul_inv]


theorem joint_abt_consecutive_density_measurable (n : ℕ) :
    Measurable (jointABTConsecutiveDensity n) := by
  unfold jointABTConsecutiveDensity
  apply Measurable.ite
  ·
    have sm : MeasurableSet {z : Fin (n+2) → ℝ | StrictMono z} := by
      rw [show {z : Fin (n+2) → ℝ | StrictMono z} =
          ⋂ i : Fin (n+2), ⋂ j : Fin (n+2), {z : Fin (n+2) → ℝ | i < j → z i < z j} by
            ext z; simp [StrictMono]]
      apply MeasurableSet.iInter
      intro i
      apply MeasurableSet.iInter
      intro j
      by_cases h : i < j
      · simpa only [h,true_implies] using measurableSet_lt
          (measurable_pi_apply i : Measurable (fun z : Fin (n+2) → ℝ => z i))
          (measurable_pi_apply j)
      · simp [h]
    exact sm.inter (measurableSet_lt measurable_const (measurable_pi_apply _))
  · exact (Finset.measurable_prod _ fun i _ =>
      ((measurable_pi_apply _).inv).ennreal_ofReal).mul (by fun_prop)
  · exact measurable_const

/-- An indexed chain with the ABT consecutive intensity has precisely the
finite Poisson window rank tests. The hypothesis is an equality of measures,
not an assertion of the desired window law. -/
theorem joint_abt_window_of_indexed_consecutive_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (z : Ω → ℤ → ℝ) (zm : ∀ i, Measurable fun ω => z ω i)
    (a b : ℝ) (ap : 0 < a) (ab : a ≤ b) (n : ℕ)
    (f : (Fin n → ℝ) → ℝ≥0∞) (fm : Measurable f)
    (law : Measure.sum (fun k : ℤ => Measure.map (fun ω => jointABTChainTuple (z ω) n k) μ) =
      volume.withDensity (jointABTConsecutiveDensity n)) :
    (∫⁻ ω, jointABTWindowTest (z ω) a b n f ∂μ) =
      ENNReal.ofReal (a/b) *
      ∫⁻ y : Fin n → ℝ, if StrictMono y ∧ (∀ i, y i ∈ Ioc a b) then
        f y * ∏ i : Fin n, ENNReal.ofReal (y i)⁻¹ else 0 := by
  rw [joint_abt_window_test_intensity μ z zm a b n f fm,law,
    lintegral_withDensity_eq_lintegral_mul _ (joint_abt_consecutive_density_measurable n)
      (joint_abt_bracket_test_measurable a b n f fm)]
  simpa only [Pi.mul_apply,mul_comm (jointABTBracketTest a b n f _)] using
    joint_abt_window_from_consecutive_density a b ap ab n f fm

end
end Erdos708
