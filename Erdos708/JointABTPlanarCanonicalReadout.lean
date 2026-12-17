import Erdos708.JointABTPlanarCouplingReduce
import Erdos708.JointABTCanonicalStickReadout
import Erdos708.JointABTPrefixRatios
import Erdos708.JointABTGoodChain

namespace Erdos708
open MeasureTheory ProbabilityTheory Finset Set Real Filter
open scoped ENNReal
noncomputable section

/-- The selected pieces of the actual canonical stick on a finite stratum
are exactly its common planar gaps and, when selected, the terminal gap. -/
theorem joint_abt_planar_canonical_readout {c : ℝ} (cu : c ≤ 1) (s : JointABTSharedStratum)
    (q : JointABTPlanarConfiguration) (hq : q ∈ jointABTPlanarStratum c s)
    (hp : ∀ i, 0 < jointABTPlanarX i q)
    (hm : StrictMono (fun i => jointABTPlanarX i q)) :
    let u := fun n => 1 - jointABTRatioSequence (fun n : ℕ => jointABTPlanarX (s.2.2-(n:ℤ)) q) 1 n
    ∃ (P : Finset ℕ) (sel : P ↪ Fin ((jointABTPlanarBandLabels s).card+1)),
      (∀ i, i ∈ P ↔ c ≤ jointStickPart 1 u i) ∧
      (∀ p : P, (jointABTPlanarSlotLocation c cu s (sel p) q : ℝ) = jointStickPart 1 u p.val) ∧
      (∀ j, j ∈ Set.range sel ↔ j ∈ jointABTPlanarCommonSlots s ∨
        (j = Fin.last _ ∧ 1-jointABTPlanarX s.2.2 q ∈ Icc c 1)) := by
  classical
  intro u
  let k := s.2.2
  let X := fun i => jointABTPlanarX i q
  let d := (jointABTPlanarBandLabels s).card
  let term := 1-X k
  have cut : X k < 1 ∧ 1 ≤ X (k+1) := (hq.2.2 k).2 rfl
  have common (i : ℤ) : i ∈ s.1 ↔ jointABTPlanarGap i q ∈ Icc c 1 ∧ i < k := by
    rw [← hq.1 i]
    unfold jointABTPlanarCommon
    constructor
    · rintro ⟨h,lt⟩
      refine ⟨h,?_⟩
      by_contra! hki
      exact (not_lt_of_ge (cut.2.trans (hm.monotone (show k+1 ≤ i+1 by omega)))) lt
    · rintro ⟨h,lt⟩
      exact ⟨h,(hm.monotone (show i+1 ≤ k by omega)).trans_lt cut.1⟩
  have sub (n : ℕ) : k-((n+1:ℕ):ℤ)+1 = k-(n:ℤ) := by omega
  have parts := joint_abt_piece_actual_gap 1 (fun n : ℕ => X (k-(n:ℤ))) zero_lt_one
    (fun n => hp _)
  have part0 : jointStickPart 1 u 0 = term := by simpa [term] using parts.1
  have partS (n : ℕ) : jointStickPart 1 u (n+1) = jointABTPlanarGap (k-((n+1:ℕ):ℤ)) q := by
    unfold jointABTPlanarGap
    rw [sub]
    exact parts.2 n
  have tband : term ∈ Icc c 1 ↔ c ≤ term := by
    change (c ≤ term ∧ term ≤ 1) ↔ _
    have ht : term ≤ 1 := sub_le_self _ (hp k).le
    exact ⟨And.left,fun h => ⟨h,ht⟩⟩
  have scommon (n : ℕ) : k-((n+1:ℕ):ℤ) ∈ s.1 ↔ c ≤ jointStickPart 1 u (n+1) := by
    rw [partS,common]
    have hn : k-((n+1:ℕ):ℤ) < k := by omega
    have hu : jointABTPlanarGap (k-((n+1:ℕ):ℤ)) q ≤ 1 := by
      unfold jointABTPlanarGap
      change X (k-((n+1:ℕ):ℤ)+1)-X (k-((n+1:ℕ):ℤ)) ≤ 1
      have h := (hm.monotone (show k-((n+1:ℕ):ℤ)+1 ≤ k by omega)).trans_lt cut.1
      have p := hp (k-((n+1:ℕ):ℤ))
      change 0 < X (k-((n+1:ℕ):ℤ)) at p
      linarith
    change ((c ≤ _ ∧ _ ≤ 1) ∧ _) ↔ _
    exact ⟨fun h => h.1.1,fun h => ⟨⟨h,hu⟩,hn⟩⟩
  let P := (s.1.image (fun i => (k-i).toNat)) ∪ (if term ∈ Icc c 1 then {0} else ∅)
  have P0 : 0 ∈ P ↔ term ∈ Icc c 1 := by
    have no : 0 ∉ s.1.image (fun i => (k-i).toNat) := by
      rw [Finset.mem_image]
      rintro ⟨i,hi,eq⟩
      have := ((common i).1 hi).2
      omega
    by_cases h : term ∈ Icc c 1 <;> simp [P,no,h]
  have PS (n : ℕ) : n+1 ∈ P ↔ k-((n+1:ℕ):ℤ) ∈ s.1 := by
    have hz : n+1 ∉ (if term ∈ Icc c 1 then ({0} : Finset ℕ) else ∅) := by split_ifs <;> simp
    rw [show n+1 ∈ P ↔ _ from Finset.mem_union, or_iff_left hz,Finset.mem_image]
    constructor
    · rintro ⟨i,hi,eq⟩
      have E : k-((n+1:ℕ):ℤ) = i := by omega
      exact E.symm ▸ hi
    · intro hi
      exact ⟨_,hi,by omega⟩
  have pick : ∀ i, i ∈ P ↔ c ≤ jointStickPart 1 u i := by
    intro i
    cases i with
    | zero => rw [P0,part0,tband]
    | succ n => exact (PS n).trans (scommon n)
  have lab (n : ℕ) (hn : n+1 ∈ P) : k-((n+1:ℕ):ℤ) ∈ jointABTPlanarBandLabels s :=
    Finset.mem_union_left _ ((PS n).mp hn)
  let F (i : ℕ) (hi : i ∈ P) : Fin (d+1) :=
    match i,hi with
    | 0,_ => Fin.last d
    | n+1,hn => ((jointABTPlanarBandEnum s).symm ⟨_,lab n hn⟩).castSucc
  have Flab (n : ℕ) (hn : n+1 ∈ P) :
      jointABTPlanarBandEnum s ((jointABTPlanarBandEnum s).symm ⟨_,lab n hn⟩) =
        ⟨k-((n+1:ℕ):ℤ),lab n hn⟩ := Equiv.apply_symm_apply _ _
  have Nlast (n : ℕ) (hn : n+1 ∈ P) : F (n+1) hn ≠ Fin.last d :=
    fun h => (Nat.ne_of_lt (((jointABTPlanarBandEnum s).symm ⟨_,lab n hn⟩).isLt))
      (congrArg Fin.val h)
  let sel : P ↪ Fin (d+1) := ⟨fun p => F p.val p.property, by
    rintro ⟨i,hi⟩ ⟨j,hj⟩ eq
    change F i hi = F j hj at eq
    apply Subtype.ext
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => exact False.elim (Nlast j hj eq.symm)
    | succ i =>
      cases j with
      | zero => exact False.elim (Nlast i hi eq)
      | succ j =>
        have ee := (jointABTPlanarBandEnum s).symm.injective (Fin.castSucc_inj.mp eq)
        have eqi := congrArg Subtype.val ee
        change k-((i+1:ℕ):ℤ)=k-((j+1:ℕ):ℤ) at eqi
        change i+1 = j+1
        omega⟩
  refine ⟨P,sel,pick,?_,?_⟩
  · rintro ⟨i,hi⟩
    cases i with
    | zero =>
      rw [part0]
      exact joint_abt_planar_slot_terminal_location c cu s q (P0.mp hi)
    | succ n =>
      rw [partS]
      change (jointABTPlanarSlotLocation c cu s
        ((jointABTPlanarBandEnum s).symm ⟨_,lab n hi⟩).castSucc q : ℝ) = _
      rw [joint_abt_planar_slot_selected_location c cu s q hq,Flab n hi]
  · intro j
    constructor
    · rintro ⟨⟨i,hi⟩,rfl⟩
      cases i with
      | zero => exact Or.inr ⟨rfl,P0.mp hi⟩
      | succ n =>
        apply Or.inl
        unfold jointABTPlanarCommonSlots
        apply Finset.mem_map.mpr
        refine ⟨(jointABTPlanarBandEnum s).symm ⟨_,lab n hi⟩, ?_,rfl⟩
        rw [Finset.mem_filter,Flab n hi]
        exact ⟨Finset.mem_univ _,(PS n).mp hi⟩
    · rintro (hc | ⟨rfl,ht⟩)
      · obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp hc
        have hcom := (Finset.mem_filter.mp hl).2
        let i := (jointABTPlanarBandEnum s l).val
        have ilt := ((common i).1 hcom).2
        let n := (k-i-1).toNat
        have ne : k-((n+1:ℕ):ℤ) = i := by dsimp [n]; omega
        have hn : n+1 ∈ P := (PS n).mpr (ne.symm ▸ hcom)
        refine ⟨⟨n+1,hn⟩,?_⟩
        change ((jointABTPlanarBandEnum s).symm ⟨_,lab n hn⟩).castSucc = l.castSucc
        apply congrArg Fin.castSucc
        apply (jointABTPlanarBandEnum s).injective
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext ne
      · exact ⟨⟨0,P0.mpr ht⟩,rfl⟩

theorem joint_abt_planar_canonical_ratios_unit {c : ℝ} (s : JointABTSharedStratum)
    (q : JointABTPlanarConfiguration) (hq : q ∈ jointABTPlanarStratum c s)
    (hp : ∀ i, 0 < jointABTPlanarX i q)
    (hm : StrictMono (fun i => jointABTPlanarX i q)) (n : ℕ) :
    let u := 1 - jointABTRatioSequence (fun n : ℕ => jointABTPlanarX (s.2.2-(n:ℤ)) q) 1 n
    0 ≤ u ∧ u ≤ 1 := by
  intro u
  let k := s.2.2
  have cut : jointABTPlanarX k q < 1 := ((hq.2.2 k).2 rfl).1
  cases n with
  | zero =>
    have E : u = 1 - jointABTPlanarX k q := by simp [u,jointABTRatioSequence,k]
    rw [E]
    exact ⟨sub_nonneg.mpr cut.le,sub_le_self _ (hp k).le⟩
  | succ n =>
    change 0 ≤ 1 - jointABTPlanarX (k-((n+1:ℕ):ℤ)) q / jointABTPlanarX (k-(n:ℤ)) q ∧
      1-jointABTPlanarX (k-((n+1:ℕ):ℤ)) q / jointABTPlanarX (k-(n:ℤ)) q ≤ 1
    have H := hm (show k-((n+1:ℕ):ℤ) < k-(n:ℤ) by omega)
    exact ⟨sub_nonneg.mpr ((div_le_one (hp _)).2 H.le),
      sub_le_self _ (div_nonneg (hp _).le (hp _).le)⟩


/-- The actual finite mark slots have the exact canonical stick readout
on every good sample of their stratum. -/
theorem joint_abt_planar_readout_of_cut_path {c : ℝ} (cp : 0<c) (cu : c≤1) (d : ℝ)
    (κ : Kernel (Icc c 1) (Icc (0:ℝ) 1)) [IsMarkovKernel κ]
    (u : JointABTPlanarConfiguration → ℕ → ℝ)
    (same : ∀ s q, q∈jointABTPlanarStratum c s →
      StrictMono (fun i => jointABTPlanarX i q) →
      u q = fun n => 1-jointABTRatioSequence (fun n : ℕ =>
        jointABTPlanarX (s.2.2-(n:ℤ)) q) 1 n) (s : JointABTSharedStratum) :
    ∀ᵐ a ∂jointABTPlanarStratumLaw c s,
      (∫ b, jointABTPlanarCanonicalHinge c d s (a,b) ∂jointABTPlanarStratumMarkKernel cu κ s a) =
      ∑ j ∈ range (⌊1/c⌋₊+1),
        jointStickInfiniteTest j 1 (u a) (jointStickMarkedTest cu j κ (jointActualDeltaPrice c j d)) /
          (j.factorial:ℝ) := by
  classical
  have good := joint_abt_planar_chain_good.filter_mono
    ((Measure.restrict_le_self : jointABTPlanarLaw.restrict (jointABTPlanarStratum c s) ≤ _).absolutelyContinuous.ae_le)
  have he := ae_restrict_mem (μ := jointABTPlanarLaw) (joint_abt_planar_stratum_measurable c s)
  filter_upwards [good,he] with q H hq
  obtain ⟨_,_,_,_,_,_,hp,hm,_,_⟩ := H
  have eqU := same s q hq hm
  obtain ⟨P,sel,psel,sloc,sset⟩ := joint_abt_planar_canonical_readout cu s q hq hp hm
  rw [← eqU] at psel sloc
  have bound (n) : 0≤u q n ∧ u q n≤1 := by
    rw [eqU]
    exact joint_abt_planar_canonical_ratios_unit s q hq hp hm n
  let loc := fun j => jointABTPlanarSlotLocation c cu s j q
  let cutOk : Prop := 1-jointABTPlanarX s.2.2 q∈Icc c 1
  let C := jointABTPlanarCommonSlots s
  have last_not : Fin.last _ ∉ C := by
    intro h
    obtain ⟨k,hk,D⟩ := Finset.mem_map.mp h
    exact Fin.castSucc_ne_last k D
  have im : (Finset.univ : Finset P).image sel = if cutOk then insert (Fin.last _) C else C := by
    ext j
    rw [Finset.mem_image]
    have r : (∃ p : P, p ∈ Finset.univ ∧ sel p=j) ↔ j ∈ Set.range sel := by simp [Set.mem_range]
    rw [r,sset j]
    change j∈C ∨ (j=Fin.last _ ∧ cutOk) ↔ _
    by_cases h : cutOk <;> simp [h,or_comm]
  have loads (b : JointABTPlanarMarks s) :
      (∑ p : P, (b (sel p) : ℝ)) = (∑ j ∈ C, (b j : ℝ)) +
        (if cutOk then (b (Fin.last _) : ℝ) else 0) := by
    calc
      _ = ∑ j ∈ (Finset.univ : Finset P).image sel, (b j : ℝ) :=
        (sum_image (f := fun j => (b j : ℝ)) sel.injective.injOn).symm
      _ = _ := by
        rw [im]

        by_cases h : cutOk
        · simp only [if_pos h, sum_insert last_not,add_comm]
        · simp [h]
  have data := joint_abt_canonical_chart_average_of_stick cp cu _ κ loc P sel (u q)
    bound psel sloc _ (joint_abt_selected_stick_rank c cp (u q) bound P (fun i hi => (psel i).mp hi)) d
  have Keq : jointABTPlanarStratumMarkKernel cu κ s q =
      Measure.pi (fun i => κ (loc i)) := by
    unfold jointABTPlanarStratumMarkKernel
    rw [joint_finite_mark_kernel_apply]
    rfl
  change (∫ b, jointABTPlanarCanonicalHinge c d s (q,b)
    ∂jointABTPlanarStratumMarkKernel cu κ s q) = _
  rw [Keq,← data]
  apply integral_congr_ae
  filter_upwards [] with b
  simp only [jointABTPlanarCanonicalHinge,loads,C,cutOk]

end
end Erdos708
