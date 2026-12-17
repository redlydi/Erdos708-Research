import Erdos708.JointABTConsecutiveMeckeTest
import Erdos708.JointABTIndexChart
import Erdos708.JointABTLabelSums

namespace Erdos708
open MeasureTheory Set Real Finset
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 450000

/-- Raw slot sums agree with chart sums, even before imposing
finiteness, by nonnegativity. -/
theorem joint_abt_global_load_slots (q : JointABTPlanarConfiguration)
    (w : ℝ×ℝ → ℝ) (wp : ∀ z, 0 ≤ w z) :
    jointABTGlobalLoad w q =
      (∑' p : ABTSlot q, ENNReal.ofReal (w (abtSlotPoint q p))).toReal := by
  rw [ENNReal.tsum_sigma']
  simp_rw [tsum_fintype]
  change (∑' k : ℤ, ∑ i, w ((q k).2 i)) =
    (∑' k : ℤ, ∑ i, ENNReal.ofReal (w ((q k).2 i))).toReal
  simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => wp _)]
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (sum_nonneg fun _ _ => wp _)]

/-- Express any residual weighted sum in terms of untouched original slots. -/
theorem joint_abt_residual_slots_sum (q : JointABTPlanarConfiguration)
    (n : ℕ) (u : ABTOrderedSlots n (ABTSlot q)) (f : ℝ×ℝ → ℝ≥0∞) :
    (∑' p : ABTSlot (abtOrderedResidual n q u),
      f (abtSlotPoint _ p)) =
    ∑' p : {p : ABTSlot q // p ∉ Set.range u.val}, f (abtSlotPoint q p.val) := by
  classical
  obtain ⟨e,ei,ep,er⟩ := abt_trace_residual_ownership n q ((abtTraceOriginal n q).symm u)
  have er' : Set.range e = (Set.range u.val)ᶜ := by
    simpa only [Equiv.apply_symm_apply] using er
  let E : ABTSlot (abtOrderedResidual n q u) ≃ {p : ABTSlot q // p ∉ Set.range u.val} :=
    Equiv.ofBijective (fun p => ⟨e p, by
      change e p ∈ (Set.range u.val)ᶜ
      rw [← er']; exact ⟨p,rfl⟩⟩)
      ⟨fun p p' h => ei (congrArg Subtype.val h),fun p => by
        have hp : p.val ∈ Set.range e := er'.symm ▸ p.property
        obtain ⟨a,ha⟩ := hp
        exact ⟨a,Subtype.ext ha⟩⟩
  rw [← Equiv.tsum_eq E]
  exact tsum_congr fun p => congrArg f (ep p).symm

theorem joint_abt_residual_slots_sum_eq (q : JointABTPlanarConfiguration)
    (n : ℕ) (u : ABTOrderedSlots n (ABTSlot q)) (f : ℝ×ℝ → ℝ≥0∞)
    (zero : ∀ j, f (abtSlotPoint q (u.val j)) = 0) :
    (∑' p : ABTSlot (abtOrderedResidual n q u), f (abtSlotPoint _ p)) =
      ∑' p : ABTSlot q, f (abtSlotPoint q p) := by
  rw [joint_abt_residual_slots_sum]
  change (∑' p : ↥((Set.range u.val)ᶜ), f (abtSlotPoint q p.val)) = _
  rw [tsum_subtype ((Set.range u.val)ᶜ) (fun p => f (abtSlotPoint q p))]
  apply tsum_congr
  intro p
  by_cases hp : p ∈ Set.range u.val
  · have H : f (abtSlotPoint q p) = 0 := by obtain ⟨j,rfl⟩ := hp; exact zero j
    rw [Set.indicator_of_not_mem (show p ∉ (Set.range u.val)ᶜ from by simpa using hp),H]
  · exact Set.indicator_of_mem hp _

theorem joint_abt_no_void_iff (q : JointABTPlanarConfiguration) (b d : ℝ)
    (finite : (∑' p : ABTSlot q,
      ENNReal.ofReal (jointABTRateWindowCountWeight b d (abtSlotPoint q p))) ≠ ⊤) :
    q ∈ jointABTRateWindowVoid b d ↔
      ∀ p : ABTSlot q, (abtSlotPoint q p).1 ∉ Ioc b d := by
  let w := jointABTRateWindowCountWeight b d
  have pos (z : ℝ×ℝ) : 0 ≤ w z := by
    unfold w jointABTRateWindowCountWeight
    split_ifs <;> norm_num
  change jointABTGlobalLoad w q = 0 ↔ _
  rw [joint_abt_global_load_slots q w pos,ENNReal.toReal_eq_zero_iff,or_iff_left finite,
    ENNReal.tsum_eq_zero]
  constructor
  · intro h p hp
    have H := h p
    have ep : w (abtSlotPoint q p) = 1 := if_pos hp
    rw [ep,ENNReal.ofReal_one] at H
    exact one_ne_zero H
  · intro h p
    have ep : w (abtSlotPoint q p) = 0 := if_neg (h p)
    rw [ep,ENNReal.ofReal_zero]

theorem joint_abt_residual_no_void_iff (q : JointABTPlanarConfiguration) (n : ℕ)
    (u : ABTOrderedSlots n (ABTSlot q)) (b d : ℝ)
    (finite : (∑' p : ABTSlot q,
      ENNReal.ofReal (jointABTRateWindowCountWeight b d (abtSlotPoint q p))) ≠ ⊤) :
    abtOrderedResidual n q u ∈ jointABTRateWindowVoid b d ↔
      ∀ p : ABTSlot q, p ∉ Set.range u.val → (abtSlotPoint q p).1 ∉ Ioc b d := by
  have frest : (∑' p : ABTSlot (abtOrderedResidual n q u),
      ENNReal.ofReal (jointABTRateWindowCountWeight b d (abtSlotPoint _ p))) ≠ ⊤ := by
    rw [joint_abt_residual_slots_sum q n u (fun z => ENNReal.ofReal (jointABTRateWindowCountWeight b d z))]
    let F (p : ABTSlot q) := ENNReal.ofReal (jointABTRateWindowCountWeight b d (abtSlotPoint q p))
    have L : (∑' p : {p : ABTSlot q // p ∉ Set.range u.val}, F p.val) ≤ ∑' p, F p := by
      change (∑' p : ↥((Set.range u.val)ᶜ), F p.val) ≤ _
      rw [tsum_subtype ((Set.range u.val)ᶜ) F]
      apply ENNReal.tsum_le_tsum
      intro p
      by_cases hp : p ∈ (Set.range u.val)ᶜ
      · rw [Set.indicator_of_mem hp]
      · rw [Set.indicator_of_not_mem hp]; exact zero_le _
    exact ne_top_of_le_ne_top finite L

  rw [joint_abt_no_void_iff _ _ _ frest]
  exact abt_ordered_residual_no_void n q u {z : ℝ×ℝ | z.1 ∈ Ioc b d}


def jointABTSlotCode (q : JointABTPlanarConfiguration) (p : ABTSlot q) : ℕ :=
  Encodable.encode (p.1,p.2.val)

theorem joint_abt_slot_code_point (q : JointABTPlanarConfiguration) (p : ABTSlot q) :
    jointABTPlanarPoint (jointABTSlotCode q p) q = abtSlotPoint q p := by
  rcases p with ⟨k,j⟩
  exact joint_abt_planar_point_encode q k j

def jointABTActiveSlot (q : JointABTPlanarConfiguration) :
    ABTSlot q ≃ {j // jointABTPlanarActive q j} :=
  Equiv.ofBijective (fun p => ⟨jointABTSlotCode q p,by
    rcases p with ⟨k,j⟩
    exact (joint_abt_planar_active_encode q k j.val).mpr j.isLt⟩)
    ⟨by
      rintro ⟨k,i⟩ ⟨l,j⟩ eq
      have h := Encodable.encode_injective (congrArg Subtype.val eq)
      have hk : k=l := congrArg Prod.fst h
      subst l
      have hi : i=j := Fin.ext (congrArg Prod.snd h)
      subst j
      rfl,
    by
      intro p
      let k := (jointABTPlanarLabel p.val).1
      let j := (jointABTPlanarLabel p.val).2
      refine ⟨⟨k,⟨j,p.property.2⟩⟩,Subtype.ext ?_⟩
      exact p.property.1⟩

/-- An ordered selection contains exactly the consecutive labels precisely
when its open rate strip contains no unselected original label. -/
theorem joint_abt_slot_consecutive_iff (q : JointABTPlanarConfiguration)
    (e : ℤ ≃ ABTSlot q) (safe : StrictAnti (fun i : ℤ => (abtSlotPoint q (e i)).1))
    (n : ℕ) (u : ABTOrderedSlots (n+1) (ABTSlot q))
    (ord : StrictAnti (fun j => (abtSlotPoint q (u.val j)).1)) :
    (∃ start : ℤ, ∀ j : Fin (n+1), e (start + (j.val:ℤ)) = u.val j) ↔
      ∀ p : ABTSlot q, (abtSlotPoint q (u.val (Fin.last n))).1 < (abtSlotPoint q p).1 →
        (abtSlotPoint q p).1 < (abtSlotPoint q (u.val 0)).1 → p ∈ Set.range u.val := by
  let code := jointABTSlotCode q
  let r (k : ℕ) := (jointABTPlanarPoint k q).1
  let act := jointABTPlanarActive q
  have A (p : ABTSlot q) : act (code p) := ((jointABTActiveSlot q) p).property
  have ci : Function.Injective code := fun p p' h =>
    (jointABTActiveSlot q).injective (Subtype.ext h)
  have cp (p : ABTSlot q) : r (code p) = (abtSlotPoint q p).1 :=
    congrArg Prod.fst (joint_abt_slot_code_point q p)
  have cov : Set.range (fun i => code (e i)) = {j | act j} := by
    ext k
    constructor
    · rintro ⟨i,rfl⟩; exact A _
    · intro hk
      let p := (jointABTActiveSlot q).symm ⟨k,hk⟩
      refine ⟨e.symm p,?_⟩
      change code (e (e.symm p)) = k
      rw [Equiv.apply_symm_apply]
      exact congrArg Subtype.val ((jointABTActiveSlot q).apply_symm_apply ⟨k,hk⟩)
  have old := joint_abt_consecutive_iff_no_residual act r (fun i => code (e i)) cov
    (by simpa only [cp] using safe) n (fun j => code (u.val j)) (fun _ => A _)
    (by simpa only [cp] using ord)
  constructor
  · intro h p hl hr
    have H := old.mp (h.imp fun s hs j => congrArg code (hs j))
      (code p) (A p) (by simpa only [cp]) (by simpa only [cp])
    exact H.imp fun j hj => ci hj
  · intro h
    obtain ⟨i,hi⟩ := old.mpr (by
      intro k ak hl hr
      let p := (jointABTActiveSlot q).symm ⟨k,ak⟩
      have hk : code p = k := congrArg Subtype.val
        ((jointABTActiveSlot q).apply_symm_apply ⟨k,ak⟩)
      rw [← hk,cp,cp] at hl hr
      exact (h p hl hr).imp (fun j hj => (congrArg code hj).trans hk))
    exact ⟨i,fun j => ci (hi j)⟩


def jointABTChosenSlots (q : JointABTPlanarConfiguration)
    (e : ℤ ≃ ABTSlot q) (n : ℕ) (s : ℤ) : ABTOrderedSlots (n+1) (ABTSlot q) :=
  ⟨fun j => e (s+(j.val:ℤ)),fun i j h => by
    have H := e.injective h
    exact Fin.ext (by omega)⟩

private theorem joint_abt_selected_slot_strict_tail (q : JointABTPlanarConfiguration)
    (e : ℤ ≃ ABTSlot q) (ord : StrictAnti (fun i : ℤ => (abtSlotPoint q (e i)).1))
    (p : ∀ a : ABTSlot q, 0 ≤ (abtSlotPoint q a).2) (n : ℕ) (s : ℤ) :
    let u := jointABTChosenSlots q e n s
    let x := (abtSlotPoint q (e s)).1
    jointABTGlobalLoad (jointABTRateTailWeight x) (abtOrderedResidual (n+1) q u) =
      jointABTCumulative (Ω := Unit) (fun i _ => (abtSlotPoint q (e i)).2) (s-1) () := by
  intro u x
  rw [joint_abt_global_load_slots _ _ (joint_abt_rate_tail_weight_nonnegative _)]
  rw [joint_abt_residual_slots_sum_eq q (n+1) u
    (fun z => ENNReal.ofReal (jointABTRateTailWeight x z))]
  · rw [← Equiv.tsum_eq e]
    unfold jointABTCumulative jointABTCumulativeENN
    congr 1
    apply tsum_congr
    intro i
    have h : x < (abtSlotPoint q (e i)).1 ↔ i ≤ s-1 := by
      change (abtSlotPoint q (e s)).1 < (abtSlotPoint q (e i)).1 ↔ _
      rw [ord.lt_iff_lt]; omega
    by_cases hi : i ≤ s-1
    · simp [jointABTRateTailWeight,h.mpr hi,hi,max_eq_left (p _)]
    · have h' : ¬ x < (abtSlotPoint q (e i)).1 := fun H => hi (h.mp H)
      simp only [jointABTRateTailWeight,if_neg h',if_neg hi,ENNReal.ofReal_zero]
  · intro j
    have le : (abtSlotPoint q (u.val j)).1 ≤ x := by
      change (abtSlotPoint q (e (s+(j.val:ℤ)))).1 ≤ (abtSlotPoint q (e s)).1
      exact ord.antitone (by omega)
    simp [jointABTRateTailWeight,not_lt_of_ge le]

private theorem joint_abt_selected_slot_positions (q : JointABTPlanarConfiguration)
    (e : ℤ ≃ ABTSlot q) (ord : StrictAnti (fun i : ℤ => (abtSlotPoint q (e i)).1))
    (p : ∀ a : ABTSlot q, 0 ≤ (abtSlotPoint q a).2)
    (finite : ∀ i : ℤ, jointABTCumulativeENN (Ω := Unit) (fun j _ => (abtSlotPoint q (e j)).2)
      i () ≠ ⊤)
    (n : ℕ) (s : ℤ) :
    let u := jointABTChosenSlots q e n s
    let z := abtSlotPoint q ∘ u.val
    jointABTSelectedPositions n z
        (jointABTGlobalLoad (jointABTRateTailWeight (z 0).1) (abtOrderedResidual (n+1) q u)) =
      (fun j : Fin (n+2) =>
        jointABTCumulative (Ω := Unit) (fun i _ => (abtSlotPoint q (e i)).2)
          (s-1+(j.val:ℤ)) ()) := by
  intro u z
  have ez : (z 0).1 = (abtSlotPoint q (e s)).1 := by
    change (abtSlotPoint q (e (s+(0:ℕ)))).1 = _
    simp
  rw [ez,joint_abt_selected_slot_strict_tail q e ord p n s]
  funext j
  rw [joint_abt_cumulative_segment (fun i => (abtSlotPoint q (e i)).2)
    s j.val finite (fun i => p _),jointABTSelectedPositions]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

/-- The deletion sum is exactly the consecutive-position intensity test,
with one surviving summand per chain start and no retained bad tuple. -/
theorem joint_abt_ordered_delete_chain_sum (q : JointABTPlanarConfiguration)
    (e : ℤ ≃ ABTSlot q) (ord : StrictAnti (fun i : ℤ => (abtSlotPoint q (e i)).1))
    (rp : ∀ a : ABTSlot q, 0 < (abtSlotPoint q a).1)
    (mp : ∀ a : ABTSlot q, 0 ≤ (abtSlotPoint q a).2)
    (finite : ∀ i : ℤ, jointABTCumulativeENN (Ω := Unit) (fun j _ => (abtSlotPoint q (e j)).2)
      i () ≠ ⊤)
    (localCount : ∀ b d : ℝ, 0 < b → (∑' p : ABTSlot q,
      ENNReal.ofReal (jointABTRateWindowCountWeight b d (abtSlotPoint q p))) ≠ ⊤)
    (n : ℕ) (g : (Fin (n+2) → ℝ) → ℝ≥0∞) :
    abtOrderedDelete (n+1) (jointABTConsecutiveDeleteTest n g) q =
      ∑' s : ℤ, g (fun j =>
        jointABTCumulative (Ω := Unit) (fun i _ => (abtSlotPoint q (e i)).2)
          (s-1+(j.val:ℤ)) ()) := by
  classical
  let U := ABTOrderedSlots (n+1) (ABTSlot q)
  let z (u : U) := abtSlotPoint q ∘ u.val
  let Good (u : U) := jointABTSelectedOrdered n (z u) ∧
    abtOrderedResidual (n+1) q u ∈ jointABTRateWindowVoid ((z u) (Fin.last n)).1 ((z u) 0).1
  let B (s : ℤ) : U := jointABTChosenSlots q e n s
  have rateinj : Function.Injective (fun p : ABTSlot q => (abtSlotPoint q p).1) := by
    intro p q' h
    have H : (abtSlotPoint q (e (e.symm p))).1 = (abtSlotPoint q (e (e.symm q'))).1 := by
      simpa only [Equiv.apply_symm_apply] using h
    exact e.symm.injective (ord.injective H)
  have ant (s : ℤ) : StrictAnti fun j => ((z (B s)) j).1 := by
    intro i j h
    change (abtSlotPoint q (e (s+(j.val:ℤ)))).1 < (abtSlotPoint q (e (s+(i.val:ℤ)))).1
    have hh : i.val < j.val := h
    exact ord (by omega)
  have pass (u : U) : Good u ↔ ∃ s : ℤ, B s = u := by
    constructor
    · intro h
      have N := (joint_abt_residual_no_void_iff q (n+1) u
        ((z u) (Fin.last n)).1 ((z u) 0).1 (localCount _ _ h.1.2)).mp h.2
      obtain ⟨s,hs⟩ := (joint_abt_slot_consecutive_iff q e ord n u h.1.1).mpr
        (fun p hl hr => by
          by_contra hp
          exact N p hp ⟨hl,hr.le⟩)
      exact ⟨s,Subtype.ext (funext hs)⟩
    · rintro ⟨s,rfl⟩
      refine ⟨⟨ant s,rp _⟩,?_⟩
      have ng := (joint_abt_slot_consecutive_iff q e ord n (B s) (ant s)).mp
        ⟨s,fun _ => rfl⟩
      apply (joint_abt_residual_no_void_iff q (n+1) (B s)
        ((z (B s)) (Fin.last n)).1 ((z (B s)) 0).1 (localCount _ _ (rp _))).mpr
      intro p hp hpw
      rcases lt_or_eq_of_le hpw.2 with he | he
      · exact hp (ng p hpw.1 he)
      · exact hp ⟨0,(rateinj he).symm⟩
  let E : ℤ ≃ {u : U // Good u} := Equiv.ofBijective
    (fun s => ⟨B s,(pass _).mpr ⟨s,rfl⟩⟩)
    ⟨fun s t h => e.injective (by
        have hh := congrArg (fun u : {u : U // Good u} => u.val.val 0) h
        change e (s+(0:ℕ)) = e (t+(0:ℕ)) at hh
        simpa using hh),
      fun u => by obtain ⟨s,hs⟩ := (pass _).mp u.property; exact ⟨s,Subtype.ext hs⟩⟩
  rw [abt_ordered_delete_original_sum]
  let F (u : U) := jointABTConsecutiveDeleteTest n g (z u,abtOrderedResidual (n+1) q u)
  change (∑' u, F u) = _
  have split : (∑' u : {u : U // Good u}, F u.val) = ∑' u, F u := by
    change (∑' u : ↥({u | Good u} : Set U), F u.val) = _
    rw [tsum_subtype {u | Good u} F]
    apply tsum_congr
    intro u
    by_cases h : Good u
    · rw [Set.indicator_of_mem (show u ∈ {v | Good v} from h)]
    · rw [Set.indicator_of_not_mem (show u ∉ {u | Good u} from h)]
      exact (if_neg h).symm
  rw [← split,← Equiv.tsum_eq E]
  apply tsum_congr
  intro s
  have G := (pass (B s)).mpr ⟨s,rfl⟩
  change F (B s) = _
  unfold F jointABTConsecutiveDeleteTest
  rw [if_pos G]
  exact congrArg g (joint_abt_selected_slot_positions q e ord mp finite n s)

end
end Erdos708
