import Erdos708.IndependentAssignment

namespace Erdos708
open Finset

def additionalSlot {A : Finset ℕ} {M W : ℕ} (slots : ExtractedSlots A M W) (i : Slot) : Prop :=
  i.2 = false ∧ slots.main i.1 ≠ none

instance {A : Finset ℕ} {M W : ℕ} (slots : ExtractedSlots A M W) (i : Slot) :
    Decidable (additionalSlot slots i) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem slotLabel_unitary {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (i : Slot) (row : i.1 ∈ A) (pos : 0 < i.1) :
    Unitary (slotLabel slots i) i.1 := by
  let d := slots.left i.1
  let e := slots.right i.1
  have mul := slots.product i.1 row
  have cop := slots.coprime i.1 row
  have ddiv : d ∣ i.1 := ⟨e,mul.symm⟩
  have dp := Nat.pos_of_dvd_of_pos ddiv pos
  have dl : Unitary d i.1 := ⟨ddiv,by
    rw [Nat.div_eq_of_eq_mul_right dp mul.symm]; exact cop⟩
  cases flag : i.2
  · have eq : i.1/d = e := Nat.div_eq_of_eq_mul_right dp mul.symm
    simpa [slotLabel, flag, eq] using unitary_complement pos dl
  · simpa [slotLabel, flag] using dl

/-- Each bucket of additional slots injects into the cofactor set of its
extraction group. The heavy group bound pays all these buckets together. -/
theorem sum_additional_slot_gcd {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (U : Finset Slot) (sub : U ⊆ A ×ˢ (univ : Finset Bool))
    (z : ℕ) (pos : 0 < z) :
    W * (∑ i ∈ U.filter (additionalSlot slots), z.gcd (slotLabel slots i)) ≤
      z.divisors.card * (M*A.card) := by
  classical
  let V := U.filter (additionalSlot slots)
  let dOf := fun i : Slot => (slots.main i.1).getD 0
  let D := V.image dOf
  let B := fun d => A.filter (fun a => slots.main a = some d)
  let C := fun d => (B d).image (· / d)
  have details (i : Slot) (hi : i ∈ V) :
      i.2 = false ∧ slots.main i.1 = some (dOf i) := by
    obtain ⟨flag,none⟩ := (mem_filter.mp hi).2
    exact ⟨flag,by cases hm : slots.main i.1 <;> simp_all [dOf]⟩
  have rows (i : Slot) (hi : i ∈ V) : i.1 ∈ A :=
    (mem_product.mp (sub (mem_filter.mp hi).1)).1
  have divs (d : ℕ) (a : ℕ) (ha : a ∈ B d) : Unitary d a := by
    obtain ⟨ra,hm⟩ := mem_filter.mp ha
    have eq := (slots.extracted a ra d hm).1
    have u := slotLabel_unitary slots (a,true) ra (bounds a ra).1
    simpa [slotLabel,eq] using u
  have facts (d : ℕ) := extracted_cofactors_card (B d) d M
    (fun a ha => bounds a (mem_filter.mp ha).1) (divs d)
  have group_ne (d : ℕ) (hd : d ∈ D) : (B d).Nonempty := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    exact ⟨i.1,mem_filter.mpr ⟨rows i hi,(details i hi).2⟩⟩
  have sums : (∑ d ∈ D, (C d).card) ≤ A.card := by
    have ce (d : ℕ) : (C d).card = (B d).card := (facts d).1
    simp_rw [ce]
    have fibre : (∑ d ∈ D, (B d).card) =
        ∑ x ∈ A.filter (fun a => slots.main a ∈ D.image some), (1 : ℕ) := by
      have each (d : ℕ) : (A.filter (fun a => slots.main a = some d)).card =
          ∑ i ∈ A.filter (fun a => slots.main a = some d), (1 : ℕ) := by simp
      simp only [B,each]
      have h := sum_fiberwise_eq_sum_filter A (D.image some) slots.main (fun _ => (1 : ℕ))
      rw [sum_image (fun _ _ _ _ eq => Option.some.inj eq)] at h
      exact h
    rw [fibre]
    simpa using card_filter_le A (fun a => slots.main a ∈ D.image some)
  have gcd := extracted_cofactor_gcd_sum z M W A.card pos D C
    (fun d _ => (facts d).2) (fun d hd => by rw [(facts d).1]; exact slots.group_heavy d (group_ne d hd))
    sums
  rw [canonical_divisors_eq z pos] at gcd
  apply le_trans _ gcd
  apply Nat.mul_le_mul_left
  rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem dOf hi)]
  apply sum_le_sum
  intro d hd
  let F := V.filter (fun i => dOf i = d)
  have maps (i : Slot) (hi : i ∈ F) : slotLabel slots i ∈ C d := by
    obtain ⟨hv,eq⟩ := mem_filter.mp hi
    have ⟨flag,hm⟩ := details i hv
    rw [eq] at hm
    have r := (slots.extracted i.1 (rows i hv) d hm).2.1
    exact mem_image.mpr ⟨i.1,mem_filter.mpr ⟨rows i hv,hm⟩,by simp [slotLabel,flag,r]⟩
  have inj : Set.InjOn (slotLabel slots) (↑F : Set Slot) := by
    intro i hi j hj eq
    obtain ⟨iv,id⟩ := mem_filter.mp hi
    obtain ⟨jv,jd⟩ := mem_filter.mp hj
    have ⟨ifl,im⟩ := details i iv
    have ⟨jfl,jm⟩ := details j jv
    rw [id] at im
    rw [jd] at jm
    have ie := (slots.extracted i.1 (rows i iv) d im).2.1
    have je := (slots.extracted j.1 (rows j jv) d jm).2.1
    have qeq : i.1/d = j.1/d := by simpa [slotLabel,ifl,jfl,ie,je] using eq
    exact Prod.ext ((Nat.div_mul_cancel (divs d _ (mem_filter.mpr ⟨rows i iv,im⟩)).1).symm.trans
      ((congrArg (·*d) qeq).trans
        (Nat.div_mul_cancel (divs d _ (mem_filter.mpr ⟨rows j jv,jm⟩)).1))) (ifl.trans jfl.symm)
  change (∑ i ∈ F, z.gcd (slotLabel slots i)) ≤ ∑ j ∈ C d, z.gcd j
  rw [← sum_image inj]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr maps) (by simp)

def forwardMain {A : Finset ℕ} {M W : ℕ} (slots : ExtractedSlots A M W) (i j : Slot) : Prop :=
  ¬ additionalSlot slots i ∧ ¬ additionalSlot slots j ∧
    (slots.chronology.rank j.1 < slots.chronology.rank i.1 ∨
      slots.chronology.rank i.1 = 0 ∧ slots.chronology.rank j.1 = 0)

instance {A : Finset ℕ} {M W : ℕ} (slots : ExtractedSlots A M W) (i j : Slot) :
    Decidable (forwardMain slots i j) :=
  inferInstanceAs (Decidable (¬ additionalSlot slots i ∧ ¬ additionalSlot slots j ∧
    (slots.chronology.rank j.1 < slots.chronology.rank i.1 ∨
      slots.chronology.rank i.1 = 0 ∧ slots.chronology.rank j.1 = 0)))

def forwardPair {A : Finset ℕ} {M W : ℕ} (slots : ExtractedSlots A M W) (i j : Slot) : Prop :=
  relevantLabels (slotLabel slots i) (slotLabel slots j) ∧
    (additionalSlot slots j ∨ forwardMain slots i j)

instance {A : Finset ℕ} {M W : ℕ} (slots : ExtractedSlots A M W) (i j : Slot) :
    Decidable (forwardPair slots i j) :=
  inferInstanceAs (Decidable (relevantLabels (slotLabel slots i) (slotLabel slots j) ∧
    (additionalSlot slots j ∨ forwardMain slots i j)))

/-- Every mixed, nonadditional slot is an eligible main or terminal label. -/
theorem main_slot_eligible {A : Finset ℕ} {M W : ℕ} (slots : ExtractedSlots A M W)
    (i : Slot) (row : i.1 ∈ A) (nonadd : ¬ additionalSlot slots i)
    (mixed : 2 ≤ (slotLabel slots i).primeFactors.card) :
    slotLabel slots i ∈ slots.eligible ∧ (slotLabel slots i)^3 ≤ M^2 := by
  cases hm : slots.main i.1 with
  | none =>
    have member : slotLabel slots i ∈ [slots.left i.1,slots.right i.1] := by
      cases flag : i.2 <;> simp [slotLabel, flag]
    exact slots.terminal_mixed i.1 row ((slots.terminal_iff _ row).mp hm) _ member mixed
  | some d =>
    have flag : i.2 = true := by
      cases e : i.2
      · exact (nonadd ⟨e,by simp [hm]⟩).elim
      · rfl
    obtain ⟨l,_,eligible,cube,_⟩ := slots.extracted i.1 row d hm
    simpa [slotLabel,flag,l] using And.intro eligible cube

/-- Two distinct main labels cannot have the same positive extraction
rank, so every compatible pair has at least one counted orientation. -/
theorem compatible_pair_orientation {A : Finset ℕ} {M W : ℕ} (slots : ExtractedSlots A M W)
    (i j : Slot) (hi : i.1 ∈ A) (hj : j.1 ∈ A)
    (rel : relevantLabels (slotLabel slots i) (slotLabel slots j)) :
    forwardPair slots i j ∨ forwardPair slots j i := by
  have swap : relevantLabels (slotLabel slots j) (slotLabel slots i) :=
    ⟨rel.1.symm, by simpa [Nat.gcd_comm] using rel.2.1, fun p pj pi => (rel.2.2 p pi pj).symm⟩
  by_cases ai : additionalSlot slots i
  · exact Or.inr ⟨swap,Or.inl ai⟩
  by_cases aj : additionalSlot slots j
  · exact Or.inl ⟨rel,Or.inl aj⟩
  rcases lt_trichotomy (slots.chronology.rank i.1) (slots.chronology.rank j.1) with lt | eq | gt
  · exact Or.inr ⟨swap,Or.inr ⟨aj,ai,Or.inl lt⟩⟩
  · by_cases zero : slots.chronology.rank i.1 = 0
    · exact Or.inl ⟨rel,Or.inr ⟨ai,aj,Or.inr ⟨zero,eq.symm.trans zero⟩⟩⟩
    · have mainEq := slots.chronology.same_rank i.1 hi j.1 hj eq
      cases h : slots.main i.1 with
      | none => exact (zero ((slots.chronology.zero_iff i.1 hi).mpr h)).elim
      | some d =>
        have hj' : slots.main j.1 = some d := mainEq.symm.trans h
        have leftI : i.2 = true := by
          cases b : i.2
          · exact (ai ⟨b,by simp [h]⟩).elim
          · rfl
        have leftJ : j.2 = true := by
          cases b : j.2
          · exact (aj ⟨b,by simp [hj']⟩).elim
          · rfl
        exact (rel.1 (by simp [slotLabel,leftI,leftJ,(slots.extracted _ hi _ h).1,
          (slots.extracted _ hj _ hj').1])).elim
  · exact Or.inl ⟨rel,Or.inr ⟨ai,aj,Or.inl gt⟩⟩

private theorem slot_fibre_le_two (U : Finset Slot) (a : ℕ) :
    (U.filter (fun i => i.1 = a)).card ≤ 2 := by
  have h : (U.filter (fun i => i.1 = a)).card ≤ (univ : Finset Bool).card := by
    apply card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
    intro i hi j hj eq
    exact Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) eq
  simpa using h

/-- The nonadditional contribution from one mixed first slot is bounded
by 2W times its divisor count. -/
theorem sum_forward_main_gcd {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (U : Finset Slot) (sub : U ⊆ A ×ˢ (univ : Finset Bool))
    (i : Slot) (hi : i ∈ U) (mixed : 2 ≤ (slotLabel slots i).primeFactors.card) :
    (∑ j ∈ U.filter (fun j => relevantLabels (slotLabel slots i) (slotLabel slots j) ∧
      forwardMain slots i j), (slotLabel slots i).gcd (slotLabel slots j)) ≤
      (slotLabel slots i).divisors.card*(2*W) := by
  let V := U.filter (fun j => relevantLabels (slotLabel slots i) (slotLabel slots j) ∧
    forwardMain slots i j)
  let z := slotLabel slots i
  have row (j) (hj : j ∈ U) : j.1 ∈ A := (mem_product.mp (sub hj)).1
  have irow := row i hi
  have pos := Nat.pos_of_dvd_of_pos (slotLabel_unitary slots i irow (bounds i.1 irow).1).1
    (bounds i.1 irow).1
  have comp (j : Slot) (hj : j ∈ V) := ((mem_filter.mp hj).2.1 : relevantLabels z (slotLabel slots j))
  have before (j : Slot) (hj : j ∈ V) := ((mem_filter.mp hj).2.2 : forwardMain slots i j)
  rcases V.eq_empty_or_nonempty with vac | ⟨j,hj⟩
  · change (∑ j ∈ V, z.gcd (slotLabel slots j)) ≤ _
    simp [vac]
  have eligible := (main_slot_eligible slots i irow (before j hj).1 mixed).1
  have close : ∀ t, 1 < t → Unitary t z → t ∈ slots.eligible := slots.closed z eligible
  have un (j) (hj : j ∈ V) : 0 < j.1 ∧ Unitary (slotLabel slots j) j.1 := by
    have r := row j (mem_filter.mp hj).1
    exact ⟨(bounds j.1 r).1,slotLabel_unitary slots j r (bounds j.1 r).1⟩
  rw [← canonical_divisors_eq z pos]
  cases hm : slots.main i.1 with
  | none =>
    have zero := (slots.chronology.zero_iff i.1 irow).mpr hm
    refine terminal_label_gcd_sum slots.terminal slots.eligible V Prod.fst (slotLabel slots)
      z W pos ?_ (fun a _ => slot_fibre_le_two V a) close slots.terminal_light un
      (fun j hj => (comp j hj).2.2) (fun j hj => (comp j hj).2.1)
    intro k hk
    have r := row k (mem_filter.mp hk).1
    have rz : slots.chronology.rank k.1 = 0 := by
      rcases (before k hk).2.2 with lt | both
      · omega
      · exact both.2
    exact (slots.terminal_iff _ r).mp ((slots.chronology.zero_iff _ r).mp rz)
  | some d =>
    have notZero : slots.chronology.rank i.1 ≠ 0 := fun h =>
      Option.noConfusion (hm.symm.trans ((slots.chronology.zero_iff _ irow).mp h))
    have flag : i.2 = true := by
      cases e : i.2
      · exact ((before j hj).1 ⟨e,by simp [hm]⟩).elim
      · rfl
    have zd : z = d := by simp [z,slotLabel,flag,(slots.extracted _ irow _ hm).1]
    have later (k) (hk : k ∈ V) : k.1 ∈ slots.chronology.before i.1 ∧ ¬ Unitary z k.1 := by
      have r := row k (mem_filter.mp hk).1
      have lt : slots.chronology.rank k.1 < slots.chronology.rank i.1 :=
        (before k hk).2.2.resolve_right (fun h => notZero h.1)
      simpa [zd] using slots.chronology.later _ irow _ r _ hm lt
    refine later_label_gcd_sum (slots.chronology.before i.1) slots.eligible V Prod.fst
      (slotLabel slots) z W pos (fun k hk => (later k hk).1)
      (fun a _ => slot_fibre_le_two V a) close ?_ ?_ (fun k hk => (comp k hk).2.2)
      (fun k hk => (comp k hk).2.1)
    · simpa [zd] using slots.chronology.least _ irow _ hm
    · intro k hk
      exact ⟨(un k hk).1,(un k hk).2,(later k hk).2⟩

/-- For ordered compatible pairs of distinct mixed labels, the total gcd
budget combines the three classes of the extraction argument. The factor
two accounts for counting both orientations. -/
theorem ordered_gcd_budget {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (U : Finset Slot) (sub : U ⊆ A ×ˢ (univ : Finset Bool)) (B : ℕ)
    (mixed : ∀ i ∈ U, 2 ≤ (slotLabel slots i).primeFactors.card)
    (divisors : ∀ i ∈ U, (slotLabel slots i).divisors.card ≤ B) :
    W * (∑ ij ∈ compatiblePairs U (slotLabel slots),
      (slotLabel slots ij.1).gcd (slotLabel slots ij.2)) ≤
      2*U.card*B*(M*A.card+2*W^2) := by
  let label := slotLabel slots
  let gcd := fun i j : Slot => (label i).gcd (label j)
  let F := fun i j => if forwardPair slots i j then gcd i j else 0
  have oriented : (∑ ij ∈ compatiblePairs U label, gcd ij.1 ij.2) ≤
      2 * ∑ i ∈ U, ∑ j ∈ U, F i j := by
    unfold compatiblePairs
    rw [sum_filter, sum_product]
    have swap : (∑ i ∈ U, ∑ j ∈ U, F j i) = ∑ i ∈ U, ∑ j ∈ U, F i j := sum_comm
    have le : (∑ i ∈ U, ∑ j ∈ U, if relevantLabels (label i) (label j) then gcd i j else 0) ≤
        ∑ i ∈ U, ∑ j ∈ U, (F i j+F j i) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      by_cases rel : relevantLabels (label i) (label j)
      · rw [if_pos rel]
        rcases compatible_pair_orientation slots i j (mem_product.mp (sub hi)).1
          (mem_product.mp (sub hj)).1 rel with fwd | bwd
        · exact Nat.le_add_right_of_le (by simp [F,fwd])
        · simpa [Nat.add_comm] using (Nat.le_add_right_of_le (m := F j i) (k := F i j) (by simp [F,bwd,gcd,Nat.gcd_comm]) : gcd i j ≤ F j i + F i j)
      · simp [rel]
    simp only [sum_add_distrib,swap, two_mul] at le ⊢
    exact le
  have per (i : Slot) (hi : i ∈ U) :
      W*(∑ j ∈ U, F i j) ≤ B*(M*A.card+2*W^2) := by
    let V := U.filter (additionalSlot slots)
    let T := U.filter (fun j => relevantLabels (label i) (label j) ∧ forwardMain slots i j)
    have h : (∑ j ∈ U, F i j) ≤
        (∑ j ∈ V, gcd i j) + ∑ j ∈ T, gcd i j := by
      simp only [V,T,sum_filter,← sum_add_distrib]
      apply sum_le_sum
      intro j hj
      by_cases fwd : forwardPair slots i j
      · rw [show F i j = gcd i j by simp [F,fwd]]
        rcases fwd.2 with add | main
        · simp [add]
        · simp [show relevantLabels (label i) (label j) ∧ forwardMain slots i j from ⟨fwd.1,main⟩]
      · simp [F,fwd]
    have row := (mem_product.mp (sub hi)).1
    have zp := Nat.pos_of_dvd_of_pos (slotLabel_unitary slots i row (bounds i.1 row).1).1
      (bounds i.1 row).1
    have adds : W*(∑ j ∈ V, gcd i j) ≤ B*(M*A.card) :=
      (sum_additional_slot_gcd slots bounds U sub (label i) zp).trans
        (Nat.mul_le_mul_right _ (divisors i hi))
    have mains : (∑ j ∈ T, gcd i j) ≤ B*(2*W) :=
      (sum_forward_main_gcd slots bounds U sub i hi (mixed i hi)).trans
        (Nat.mul_le_mul_right _ (divisors i hi))
    calc
      _ ≤ W*((∑ j ∈ V, gcd i j) + ∑ j ∈ T, gcd i j) := Nat.mul_le_mul_left _ h
      _ ≤ B*(M*A.card) + W*(B*(2*W)) := by
        rw [Nat.mul_add]
        exact Nat.add_le_add adds (Nat.mul_le_mul_left _ mains)
      _ = _ := by ring
  calc
    _ ≤ W*(2*∑ i ∈ U, ∑ j ∈ U, F i j) := Nat.mul_le_mul_left _ oriented
    _ = 2*∑ i ∈ U, W * ∑ j ∈ U, F i j := by rw [← mul_sum]; ac_rfl
    _ ≤ 2*∑ _ ∈ U, B*(M*A.card+2*W^2) := Nat.mul_le_mul_left _
      (sum_le_sum per)
    _ = _ := by simp [Nat.mul_assoc]

end Erdos708
