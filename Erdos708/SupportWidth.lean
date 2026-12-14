import Erdos708.Problem
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat

namespace Erdos708
open Finset

private theorem support_disjoint_card (Q : Finset (Finset ℕ)) (G : Finset ℕ → Finset ℕ)
    (dis : ∀ S ∈ Q, ∀ T ∈ Q, S ≠ T → Disjoint (G S) (G T)) :
    (Q.biUnion G).card = ∑ S ∈ Q, (G S).card := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert S Q hs ih =>
    have d : Disjoint (G S) (Q.biUnion G) := by
      apply disjoint_left.mpr
      intro b hb h
      obtain ⟨T,hT,hbT⟩ := mem_biUnion.mp h
      exact disjoint_left.mp (dis S (mem_insert_self ..) T (mem_insert_of_mem hT)
        (fun e => hs (e ▸ hT))) hb hbT
    rw [biUnion_insert, card_union_of_disjoint d, sum_insert hs,
      ih (fun T ht U hu ne => dis T (mem_insert_of_mem ht) U (mem_insert_of_mem hu) ne)]

/-- Process the supports from smallest to largest. G records new target
points and C records distinct charged source rows for each support. -/
private theorem support_charges (P : Finset (Finset ℕ)) (V : Finset ℕ → Finset ℕ)
    (capacity : ∀ S ∈ P, S.card ≤ (V S).card)
    (mono : ∀ T ∈ P, ∀ S ∈ P, T ⊆ S → V T ⊆ V S) :
    ∃ G C : Finset ℕ → Finset ℕ,
      (∀ S ∈ P, G S ⊆ V S ∧ C S ⊆ S ∧ (G S).card = (C S).card) ∧
      (∀ S ∈ P, ∀ T ∈ P, S ≠ T → Disjoint (G S) (G T)) ∧
      (∀ T ∈ P, ∀ S ∈ P, T ⊆ S → T ≠ S → Disjoint (C T) (C S)) ∧
      (∀ S ∈ P, S.card ≤ ((P.biUnion G) ∩ V S).card) := by
  classical
  induction P using Finset.strongInduction with
  | H P ih =>
    rcases P.eq_empty_or_nonempty with rfl | ne
    · exact ⟨fun _=>∅,fun _=>∅,by simp,by simp,by simp,by simp⟩
    obtain ⟨S,hS,largest⟩ := P.exists_max_image Finset.card ne
    let Q := P.erase S
    have pQ (T : Finset ℕ) (ht : T ∈ Q) : T ∈ P := mem_of_mem_erase ht
    have sq : S ∉ Q := not_mem_erase _ _
    obtain ⟨G,C,gc,dg,dc,cover⟩ := ih Q (erase_ssubset hS)
      (fun T ht => capacity T (pQ T ht))
      (fun T ht U hu h => mono T (pQ T ht) U (pQ U hu) h)
    let B := Q.biUnion G
    let U := Q.filter (fun T => T ⊆ S)
    let R := U.biUnion C
    let h := S.card - (B ∩ V S).card
    have rs : R ⊆ S := by
      intro a ha
      obtain ⟨T,hT,hc⟩ := mem_biUnion.mp ha
      obtain ⟨tq,ts⟩ := mem_filter.mp hT
      exact ts ((gc T tq).2.1 hc)
    have vb : U.biUnion G ⊆ B ∩ V S := by
      intro b hb
      obtain ⟨T,hT,hbT⟩ := mem_biUnion.mp hb
      obtain ⟨tq,ts⟩ := mem_filter.mp hT
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨T,tq,hbT⟩,
        mono T (pQ T tq) S hS ts ((gc T tq).1 hbT)⟩
    have rc : R.card ≤ (B ∩ V S).card := by
      calc
        R.card ≤ ∑ T ∈ U, (C T).card := card_biUnion_le
        _ = ∑ T ∈ U, (G T).card := sum_congr rfl
          (fun T ht => (gc T (mem_filter.mp ht).1).2.2.symm)
        _ = (U.biUnion G).card := (support_disjoint_card U G
          (fun T ht W hw n => dg T (mem_filter.mp ht).1 W (mem_filter.mp hw).1 n)).symm
        _ ≤ _ := card_le_card vb
    have targetRoom : h ≤ (V S \ B).card := by
      have e := card_sdiff_add_card_inter (V S) B
      rw [inter_comm (V S) B] at e
      have cap := capacity S hS
      dsimp [h]
      omega
    have sourceRoom : h ≤ (S \ R).card := by
      rw [card_sdiff rs]
      dsimp [h]
      omega
    obtain ⟨N,ns,nc⟩ := exists_subset_card_eq targetRoom
    obtain ⟨E,es,ec⟩ := exists_subset_card_eq sourceRoom
    let G' := fun T : Finset ℕ => if T=S then N else G T
    let C' := fun T : Finset ℕ => if T=S then E else C T
    have gg (T : Finset ℕ) (ht : T ∈ Q) : G' T=G T :=
      if_neg (mem_erase.mp ht).1
    have cc (T : Finset ℕ) (ht : T ∈ Q) : C' T=C T :=
      if_neg (mem_erase.mp ht).1
    have gS : G' S=N := by simp [G']
    have cS : C' S=E := by simp [C']
    have oldB : Q.biUnion G'=B := by
      change Q.biUnion G'=Q.biUnion G
      ext b
      simp only [mem_biUnion]
      constructor
      · rintro ⟨T,ht,hb⟩
        exact ⟨T,ht,gg T ht ▸ hb⟩
      · rintro ⟨T,ht,hb⟩
        exact ⟨T,ht,(gg T ht).symm ▸ hb⟩
    have unionB : (insert S Q).biUnion G'=N ∪ B := by
      rw [biUnion_insert,gS,oldB]
    have fresh (T : Finset ℕ) (ht : T ∈ Q) : Disjoint N (G T) := by
      apply disjoint_left.mpr
      intro b hn hg
      exact (mem_sdiff.mp (ns hn)).2 (mem_biUnion.mpr ⟨T,ht,hg⟩)
    have join : insert S Q=P := insert_erase hS
    rw [← join]
    refine ⟨G',C',?_,?_,?_,?_⟩
    · intro T ht
      rcases mem_insert.mp ht with rfl | ht
      · rw [gS,cS]
        exact ⟨ns.trans sdiff_subset,es.trans sdiff_subset,nc.trans ec.symm⟩
      · rw [gg T ht,cc T ht]
        exact gc T ht
    · intro T ht W hw neq
      rcases mem_insert.mp ht with rfl | ht
      · have hw' := (mem_insert.mp hw).resolve_left neq.symm
        rw [gS,gg W hw']
        exact fresh W hw'
      · rcases mem_insert.mp hw with rfl | hw
        · rw [gg T ht,gS]
          exact (fresh T ht).symm
        · rw [gg T ht,gg W hw]
          exact dg T ht W hw neq
    · intro T ht W hw inc neq
      rcases mem_insert.mp ht with rfl | ht
      · have hw' := (mem_insert.mp hw).resolve_left neq.symm
        exact (neq (eq_of_subset_of_card_le inc (largest W (pQ W hw')))).elim
      · rcases mem_insert.mp hw with rfl | hw
        · rw [cc T ht,cS]
          apply disjoint_left.mpr
          intro a ha he
          exact (mem_sdiff.mp (es he)).2
            (mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨ht,inc⟩,ha⟩)
        · rw [cc T ht,cc W hw]
          exact dc T ht W hw inc neq
    · intro T ht
      rw [unionB]
      rcases mem_insert.mp ht with e | ht
      · subst T
        have d : Disjoint N (B ∩ V S) := by
          apply disjoint_left.mpr
          intro b hn hb
          exact (mem_sdiff.mp (ns hn)).2 (mem_inter.mp hb).1
        have inc : N ∪ (B ∩ V S) ⊆ (N ∪ B) ∩ V S := by
          intro b hb
          rcases mem_union.mp hb with hn | hb
          · exact mem_inter.mpr ⟨mem_union_left _ hn,(mem_sdiff.mp (ns hn)).1⟩
          · exact mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp hb).1,(mem_inter.mp hb).2⟩
        have c := card_le_card inc
        rw [card_union_of_disjoint d,nc] at c
        dsimp [h] at c
        omega
      · refine (cover T ht).trans (card_le_card ?_)
        intro b hb
        exact mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp hb).1,(mem_inter.mp hb).2⟩

/-- Distinct nonempty prime-power supports of the source. Equal support
sets from different primes or levels are identified. -/
noncomputable def primeLevelSupports (A : Finset ℕ) : Finset (Finset ℕ) := by
  classical
  exact A.powerset.filter (fun S => S.Nonempty ∧
    ∃ p j : ℕ, p.Prime ∧ 0<j ∧ S=A.filter (fun a => p^j ∣ a))

/-- Maximum size of an inclusion-antichain of supports containing a. -/
noncomputable def supportWidth (A : Finset ℕ) (a : ℕ) : ℕ := by
  classical
  exact ((primeLevelSupports A).powerset.filter
    (fun Q => (∀ S ∈ Q, a ∈ S) ∧
      ∀ S ∈ Q, ∀ T ∈ Q, S ≠ T → ¬ S ⊆ T)).sup Finset.card

/-- REPORT Theorem 3: the actual shifted-interval product covering
number is bounded by the sum of the local support widths. -/
theorem tau_le_support_width (A : Finset ℕ) (s M : ℕ)
    (bounds : ∀ a ∈ A, 0<a ∧ a≤M) :
    tau A (window s M) ≤ ∑ a ∈ A, supportWidth A a := by
  classical
  let P := primeLevelSupports A
  let I := window s M
  let V := fun S : Finset ℕ => I.filter (fun b => S.gcd id ∣ b)
  have info (S : Finset ℕ) (hs : S ∈ P) : S ⊆ A ∧ S.Nonempty := by
    change S ∈ primeLevelSupports A at hs
    unfold primeLevelSupports at hs
    exact ⟨mem_powerset.mp (mem_filter.mp hs).1,(mem_filter.mp hs).2.1⟩
  have capacity (S : Finset ℕ) (hs : S ∈ P) : S.card ≤ (V S).card := by
    let q := S.gcd id
    obtain ⟨a,ha⟩ := (info S hs).2
    have qpos : 0<q := by
      apply Nat.pos_of_ne_zero
      intro z
      have d : q ∣ a := Finset.gcd_dvd (f:=id) ha
      rw [z] at d
      exact (bounds a ((info S hs).1 ha)).1.ne' (by simpa using d)
    change S.card ≤ (I.filter (q ∣ ·)).card
    apply card_le_card_of_injOn (fun a => a+s/q*q)
    · intro b hb
      obtain ⟨bp,bM⟩ := bounds b ((info S hs).1 hb)
      have hd : q ∣ b := Finset.gcd_dvd (f:=id) hb
      have qb := Nat.le_of_dvd bp hd
      have rem := Nat.mod_lt s qpos
      have divmod := Nat.mod_add_div s q
      have prodle := Nat.div_mul_le_self s q
      apply mem_filter.mpr
      constructor
      · apply mem_Ioc.mpr
        rw [Nat.mul_comm q] at divmod
        omega
      · exact dvd_add hd (dvd_mul_left q _)
    · intro a _ b _ e
      exact Nat.add_right_cancel e
  have mono (T : Finset ℕ) (ht : T ∈ P) (S : Finset ℕ) (hs : S ∈ P)
      (incl : T ⊆ S) : V T ⊆ V S := by
    have d : S.gcd id ∣ T.gcd id := Finset.dvd_gcd
      (fun a ha => Finset.gcd_dvd (f:=id) (incl ha))
    intro b hb
    obtain ⟨bi,hb'⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨bi,d.trans hb'⟩
  obtain ⟨G,C,gc,dg,dc,cover⟩ := support_charges P V capacity mono
  let B := P.biUnion G
  have inside : B ⊆ I := by
    intro b hb
    obtain ⟨S,hs,hbS⟩ := mem_biUnion.mp hb
    exact (mem_filter.mp ((gc S hs).1 hbS)).1
  have allLevels : Covers M A B := by
    intro p hp j hj small
    let S := A.filter (p^j ∣ ·)
    change S.card ≤ countLevel B (p^j)
    rcases S.eq_empty_or_nonempty with h | sn
    · simp [h]
    · have hs : S ∈ P := by
        change S ∈ primeLevelSupports A
        unfold primeLevelSupports
        exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),sn,p,j,hp,hj,rfl⟩
      have div : p^j ∣ S.gcd id := Finset.dvd_gcd
        (fun a ha => (mem_filter.mp ha).2)
      have inc : B ∩ V S ⊆ B.filter (p^j ∣ ·) := by
        intro b hb
        obtain ⟨bb,hv⟩ := mem_inter.mp hb
        exact mem_filter.mpr ⟨bb,div.trans (mem_filter.mp hv).2⟩
      exact (cover S hs).trans (card_le_card inc)
  have localWidth (a : ℕ) : (P.filter (fun S=>a∈C S)).card ≤ supportWidth A a := by
    let Q := P.filter (fun S=>a∈C S)
    have hQ : Q ∈ (primeLevelSupports A).powerset.filter
        (fun Q => (∀ S ∈ Q, a ∈ S) ∧
          ∀ S ∈ Q, ∀ T ∈ Q, S ≠ T → ¬ S ⊆ T) := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (filter_subset _ _),?_,?_⟩
      · intro S hs
        obtain ⟨sp,sc⟩ := mem_filter.mp hs
        exact (gc S sp).2.1 sc
      · intro S hs T ht neq inc
        obtain ⟨sp,sc⟩ := mem_filter.mp hs
        obtain ⟨tp,tc⟩ := mem_filter.mp ht
        exact disjoint_left.mp (dc S sp T tp inc neq) sc tc
    unfold supportWidth
    exact Finset.le_sup (f:=Finset.card) hQ
  have double : (∑ S ∈ P, (C S).card) =
      ∑ a ∈ A, (P.filter (fun S=>a∈C S)).card := by
    calc
      _ = ∑ S ∈ P, ∑ a ∈ A, (if a∈C S then 1 else 0 : ℕ) := by
        apply sum_congr rfl
        intro S hs
        rw [← sum_filter]
        have e : A.filter (fun a=>a∈C S)=C S := by
          ext a
          simp only [mem_filter]
          exact ⟨fun h=>h.2,fun h=>⟨(info S hs).1 ((gc S hs).2.1 h),h⟩⟩
        simp [e]
      _ = ∑ a ∈ A, ∑ S ∈ P, (if a∈C S then 1 else 0 : ℕ) := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro a ha
        rw [← sum_filter]
        simp
  have cost : B.card ≤ ∑ a ∈ A, supportWidth A a := by
    calc
      B.card = ∑ S ∈ P, (G S).card := support_disjoint_card P G dg
      _ = ∑ S ∈ P, (C S).card := sum_congr rfl (fun S hs=>(gc S hs).2.2)
      _ = ∑ a ∈ A, (P.filter (fun S=>a∈C S)).card := double
      _ ≤ _ := sum_le_sum (fun a _=>localWidth a)
  have bpos : ∀ b ∈ B, b≠0 := by
    intro b hb
    have h := (mem_Ioc.mp (inside hb)).1
    omega
  have adm := admissible_of_covers (fun a ha=>(bounds a ha).1.ne') bpos
    (fun a ha=>(bounds a ha).2) allLevels
  exact (Nat.sInf_le (s:=sizes I (Admissible A)) ⟨B,inside,adm,rfl⟩).trans cost

/-- The laminar-support consequence of REPORT Theorem 3. -/
theorem tau_le_laminar_supports (A : Finset ℕ) (s M : ℕ)
    (bounds : ∀ a ∈ A, 0<a ∧ a≤M)
    (lam : ∀ S ∈ primeLevelSupports A, ∀ T ∈ primeLevelSupports A,
      S⊆T ∨ T⊆S ∨ Disjoint S T) :
    tau A (window s M) ≤ A.card := by
  classical
  have w (a : ℕ) : supportWidth A a ≤ 1 := by
    unfold supportWidth
    apply Finset.sup_le
    intro Q hQ
    obtain ⟨sub,cont,anti⟩ := mem_filter.mp hQ
    have qs := mem_powerset.mp sub
    by_contra! h
    obtain ⟨S,hs⟩ := card_pos.mp (show 0<Q.card by omega)
    have cp : 0<(Q.erase S).card := by rw [card_erase_of_mem hs]; omega
    obtain ⟨T,ht⟩ := card_pos.mp cp
    obtain ⟨ne,tq⟩ := mem_erase.mp ht
    rcases lam S (qs hs) T (qs tq) with inc | inc | dis
    · exact anti S hs T tq ne.symm inc
    · exact anti T tq S hs ne inc
    · exact disjoint_left.mp dis (cont S hs) (cont T tq)
  calc
    _ ≤ ∑ a ∈ A, supportWidth A a := tau_le_support_width A s M bounds
    _ ≤ ∑ _a ∈ A, 1 := sum_le_sum (fun a _=>w a)
    _ = _ := by simp

end Erdos708
