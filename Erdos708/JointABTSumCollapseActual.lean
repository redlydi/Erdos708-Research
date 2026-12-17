import Erdos708.JointABTSumCollapse
import Erdos708.JointABTConsecutiveRecovery

namespace Erdos708
open MeasureTheory Set Real Finset
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 300000

/-- The order on the original labels agrees with the actual ABT index. -/
theorem joint_abt_slot_enum_exists (q : JointABTPlanarConfiguration)
    (cover : Set.range (fun i : ℤ =>
      jointABTIndex jointABTPlanarLogRate jointABTPlanarActive i q) =
      {j | jointABTPlanarActive q j})
    (ord : StrictAnti (fun i : ℤ => (jointABTPlanarOrdered i q).1)) :
    ∃ e : ℤ ≃ ABTSlot q, ∀ i, abtSlotPoint q (e i) = jointABTPlanarOrdered i q := by
  let I (i : ℤ) := jointABTIndex jointABTPlanarLogRate jointABTPlanarActive i q
  have act (i : ℤ) : jointABTPlanarActive q (I i) := by
    exact (Set.ext_iff.mp cover (I i)).mp ⟨i,rfl⟩
  let J (i : ℤ) : {j // jointABTPlanarActive q j} := ⟨I i,act i⟩
  have inj : Function.Injective J := by
    intro i j h
    have hh : I i = I j := congrArg (fun a : {a // jointABTPlanarActive q a} => a.val) h
    have H : (jointABTPlanarOrdered i q).1 = (jointABTPlanarOrdered j q).1 := by
      change (jointABTPlanarPoint (I i) q).1 = (jointABTPlanarPoint (I j) q).1
      rw [hh]
    exact ord.injective H
  have sur : Function.Surjective J := by
    intro j
    have hj : j.val ∈ Set.range I := (Set.ext_iff.mp cover j.val).mpr j.property
    obtain ⟨i,h⟩ := hj
    refine ⟨i,Subtype.ext ?_⟩
    change I i = j.val
    exact h
  let e := (Equiv.ofBijective J ⟨inj,sur⟩).trans (jointABTActiveSlot q).symm
  refine ⟨e,fun i => ?_⟩
  have hh : (jointABTActiveSlot q) ((jointABTActiveSlot q).symm (J i)) = J i :=
    (jointABTActiveSlot q).apply_symm_apply (J i)
  have hv : jointABTSlotCode q (e i) = I i := by
    change ((jointABTActiveSlot q) ((jointABTActiveSlot q).symm (J i))).val = (J i).val
    rw [hh]
  calc
    _ = jointABTPlanarPoint (jointABTSlotCode q (e i)) q :=
      (joint_abt_slot_code_point q (e i)).symm
    _ = _ := congrArg (fun j => jointABTPlanarPoint j q) hv

/-- The canonical pointwise result used before a.e. integration. -/
theorem joint_abt_ordered_delete_actual_chain_sum (q : JointABTPlanarConfiguration)
    (cover : Set.range (fun i : ℤ =>
      jointABTIndex jointABTPlanarLogRate jointABTPlanarActive i q) =
      {j | jointABTPlanarActive q j})
    (ord : StrictAnti (fun i : ℤ => (jointABTPlanarOrdered i q).1))
    (rp : ∀ a : ABTSlot q, 0 < (abtSlotPoint q a).1)
    (mp : ∀ a : ABTSlot q, 0 ≤ (abtSlotPoint q a).2)
    (finite : ∀ i : ℤ, jointABTCumulativeENN (fun j q => (jointABTPlanarOrdered j q).2)
      i q ≠ ⊤)
    (localCount : ∀ b d : ℝ, 0 < b → (∑' p : ABTSlot q,
      ENNReal.ofReal (jointABTRateWindowCountWeight b d (abtSlotPoint q p))) ≠ ⊤)
    (n : ℕ) (g : (Fin (n+2) → ℝ) → ℝ≥0∞) :
    abtOrderedDelete (n+1) (jointABTConsecutiveDeleteTest n g) q =
      ∑' s : ℤ, g (fun j => jointABTPlanarX (s-1+(j.val:ℤ)) q) := by
  obtain ⟨e,he⟩ := joint_abt_slot_enum_exists q cover ord
  have hf (i : ℤ) :
      jointABTCumulativeENN (Ω := Unit) (fun j _ => (abtSlotPoint q (e j)).2) i () =
        jointABTCumulativeENN (fun j q => (jointABTPlanarOrdered j q).2) i q := by
    unfold jointABTCumulativeENN
    simp_rw [he]
  have od : StrictAnti (fun i : ℤ => (abtSlotPoint q (e i)).1) := by
    simpa only [he] using ord
  rw [joint_abt_ordered_delete_chain_sum q e od rp mp
    (fun i => (hf i).symm ▸ finite i) localCount]
  apply tsum_congr
  intro s
  apply congrArg g
  funext j
  exact congrArg ENNReal.toReal (hf _)

theorem joint_abt_slot_count_eq_chart_count (q : JointABTPlanarConfiguration) (b d : ℝ) :
    (∑' p : ABTSlot q,
      ENNReal.ofReal (jointABTRateWindowCountWeight b d (abtSlotPoint q p))) =
    ∑' k : ℤ, ∑ i, if ((q k).2 i).1 ∈ Ioc b d then (1:ℝ≥0∞) else 0 := by
  rw [ENNReal.tsum_sigma']
  simp_rw [tsum_fintype]
  apply tsum_congr
  intro k
  apply Finset.sum_congr rfl
  intro i _
  change ENNReal.ofReal (jointABTRateWindowCountWeight b d ((q k).2 i)) = _
  unfold jointABTRateWindowCountWeight
  split_ifs <;> simp


/-- The selected rate starts at mark index s, hence position index s−1.
Reindexing the bi-infinite sum by one gives precisely the intensity convention. -/
theorem joint_abt_shifted_chain_sum (q : JointABTPlanarConfiguration)
    (n : ℕ) (g : (Fin (n+2) → ℝ) → ℝ≥0∞) :
    (∑' s : ℤ, g (fun j => jointABTPlanarX (s-1+(j.val:ℤ)) q)) =
      ∑' s : ℤ, g (jointABTChainTuple (fun i => jointABTPlanarX i q) n s) := by
  let e : ℤ ≃ ℤ :=
    ⟨fun s => s-1,fun s => s+1,fun s => by dsimp; omega,fun s => by dsimp; omega⟩
  exact e.tsum_eq (fun s => g (jointABTChainTuple (fun i => jointABTPlanarX i q) n s))

/-- The a.e. deterministic collapse and the reduced Mecke integral identify the
entire consecutive-tuple intensity measure, not just its continuous tests. -/
theorem joint_abt_actual_consecutive_law_of_tests (n : ℕ)
    (collapse : ∀ (g : (Fin (n+2) → ℝ) → ℝ≥0∞), Measurable g →
      ∀ᵐ q ∂jointABTPlanarLaw,
        abtOrderedDelete (n+1) (jointABTConsecutiveDeleteTest n g) q =
          ∑' s : ℤ, g (fun j => jointABTPlanarX (s-1+(j.val:ℤ)) q))
    (mecke : ∀ (g : (Fin (n+2) → ℝ) → ℝ≥0∞), Measurable g →
      (∫⁻ q, abtOrderedDelete (n+1) (jointABTConsecutiveDeleteTest n g) q ∂jointABTPlanarLaw) =
        ∫⁻ z, g z ∂volume.withDensity (jointABTConsecutiveDensity n)) :
    Measure.sum (fun s : ℤ =>
      Measure.map (fun q => jointABTChainTuple (fun i => jointABTPlanarX i q) n s)
        jointABTPlanarLaw) = volume.withDensity (jointABTConsecutiveDensity n) := by
  let z (s : ℤ) (q : JointABTPlanarConfiguration) :=
    jointABTChainTuple (fun i => jointABTPlanarX i q) n s
  have zm (s : ℤ) : Measurable (z s) :=
    measurable_pi_iff.mpr (fun j => joint_abt_planar_X_measurable (s+(j.val:ℤ)))
  apply Measure.ext
  intro S hs
  let g : (Fin (n+2) → ℝ) → ℝ≥0∞ := S.indicator (fun _ => 1)
  have gm : Measurable g := measurable_const.indicator hs
  have law := mecke g gm
  have ae : (fun q => abtOrderedDelete (n+1) (jointABTConsecutiveDeleteTest n g) q)
      =ᵐ[jointABTPlanarLaw] (fun q => ∑' s : ℤ, g (z s q)) := by
    filter_upwards [collapse g gm] with q h
    exact h.trans (joint_abt_shifted_chain_sum q n g)
  rw [lintegral_congr_ae ae,lintegral_tsum (f := fun s q => g (z s q)) (fun s => (gm.comp (zm s)).aemeasurable)] at law
  have H (s : ℤ) : (∫⁻ q, g (z s q) ∂jointABTPlanarLaw) = (jointABTPlanarLaw.map (z s)) S := by
    rw [← lintegral_map gm (zm s)]
    exact (lintegral_indicator hs (fun _ => 1)).trans (setLIntegral_one S)
  simp_rw [H] at law
  change Measure.sum (fun s => jointABTPlanarLaw.map (z s)) S = _
  rw [Measure.sum_apply _ hs]
  exact law.trans ((lintegral_indicator hs (fun _ => 1)).trans (setLIntegral_one S))

end
end Erdos708
