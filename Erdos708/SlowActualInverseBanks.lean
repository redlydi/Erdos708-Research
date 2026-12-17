import Erdos708.SlowActualInverseMass
import Erdos708.SlowActualSaturation
import Erdos708.SlowBoundaryPayment
import Erdos708.CoverageCompletion

namespace Erdos708
open Finset
noncomputable section

/-!
Source: `reports/03-transfer/erdos708-slow-density-and-fixed-gap.md`,
§10 (13)–(14). Pay the actual second-largest priced external prime, with
all omitted cofactors included in its source multiplicity. Exact smooth
profiles partition the target; no target rank restriction is imposed.

This finite application retains the long-bank scale explicitly. Its
fixed-c specialization and the ordered error limits are separate steps.
Candidates require GitHub CI kernel and foundational audit.
-/

private theorem slow_inverse_bank_sup_mem (S : Finset ℕ) (ne : S.Nonempty) :
    S.sup id ∈ S := by
  obtain ⟨p,hp,eq⟩ := exists_mem_eq_sup S ne id
  simpa only [eq,id_eq] using hp

/-- §10: singleton banks for the actual second-largest priced factor,
summed over disjoint unsaturated exact smooth profiles. -/
theorem slow_actual_inverse_unsaturated_banks
    (s M U : ℕ) (D : Finset ℕ) (ell : ℝ) (z : ℕ → ℝ)
    (src : D ⊆ window 0 M) (hu : 2 ≤ U) (um : U ≤ M)
    (vl : 20 ≤ Real.log (U:ℝ)) (el : 21 ≤ ell)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1)
    (sf : ∀ a ∈ D, ∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a)
    (long : ∀ a ∈ D, Real.exp (200*ell*Real.log (U:ℝ))^2 ≤
      (M:ℝ)/slowActualProfile U a) :
    let profile := slowActualProfile U
    let core := slowActualLoad U z
    let Z := slowActualLoad M z
    let P := (primesTo M).filter (fun p => U < p ∧ 0 < z p)
    let R := fun a => P.filter (· ∣ a)
    let q := fun a => ((R a).erase ((R a).sup id)).sup id
    let T := D.filter (fun a => core (profile a) < 1)
    let Iu := (window s M).filter (fun b => core (profile b) < 1)
    let ε := 5*Real.exp (9/10)*Real.exp (-90*ell)
    ε ≤ 1/2 →
    (∑ a ∈ T, max (Z a-2) 0) ≤
      (1+4*ε)*(∑ b ∈ Iu, max (Z b-1) 0)+
        (∑ a ∈ T, if 2 ≤ (R a).card then max ((R a).sum z-z (q a)-1) 0 else 0) := by
  classical
  intro profile core Z P R q T Iu ε small
  let charge := fun a => if 2 ≤ (R a).card then
    max (core (profile a)+z (q a)-1) 0 else 0
  let residual := fun a => if 2 ≤ (R a).card then
    max ((R a).sum z-z (q a)-1) 0 else 0
  let F := T.image profile
  let S := fun (X : Finset ℕ) (h : ℕ) =>
    X.filter (fun b => h ∣ b ∧ ∀ p ∈ primesTo U, ¬p ∣ b/h)
  have pos (a : ℕ) (ad : a ∈ D) : 0 < a := (mem_Ioc.mp (src ad)).1
  have tsub : T ⊆ D := filter_subset _ _
  have ps : P ⊆ (primesTo M).filter (fun p => U < p) := by
    intro p pp
    obtain ⟨pm,pu,zp⟩ := mem_filter.mp pp
    exact mem_filter.mpr ⟨pm,pu⟩
  have pr (p : ℕ) (pp : p ∈ P) : p.Prime :=
    (mem_filter.mp (mem_filter.mp pp).1).2
  have qp (a : ℕ) (rank : 2 ≤ (R a).card) : q a ∈ R a := by
    have ne : (R a).Nonempty := card_pos.mp (by omega)
    have first := slow_inverse_bank_sup_mem (R a) ne
    have second : ((R a).erase ((R a).sup id)).Nonempty := card_pos.mp (by
      rw [card_erase_of_mem first]
      omega)
    exact mem_of_mem_erase (slow_inverse_bank_sup_mem _ second)
  have load (a : ℕ) (ad : a ∈ D) : Z a = core (profile a)+(R a).sum z := by
    let Q := (primesTo M).filter (fun p => U < p)
    have base := (slow_actual_profile_load M U a P z um (pos a ad) price ps).2 (sf a ad)
    have incl : R a ⊆ Q.filter (· ∣ a/profile a) := by
      intro p hp
      obtain ⟨pp,pd⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨ps pp,
        (slow_actual_external_profile_dvd M U a p (pos a ad) (ps pp)).mp pd⟩
    have eq : (R a).sum z = (Q.filter (· ∣ a/profile a)).sum z := by
      apply sum_subset incl
      intro p hp absent
      have pm := (mem_filter.mp (mem_filter.mp hp).1).1
      have nonneg := (price p pm).1
      apply le_antisymm _ nonneg
      apply le_of_not_gt
      intro positive
      apply absent
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨pm,(mem_filter.mp (mem_filter.mp hp).1).2,positive⟩,
        (slow_actual_external_profile_dvd M U a p (pos a ad)
          (mem_filter.mp hp).1).mpr (mem_filter.mp hp).2⟩
    change Z a = core (profile a)+(Q.filter (· ∣ a/profile a)).sum z at base
    rwa [← eq] at base
  have point (a : ℕ) (aT : a ∈ T) : max (Z a-2) 0 ≤ charge a+residual a := by
    rw [load a (tsub aT)]
    by_cases rank : 2 ≤ (R a).card
    · simpa only [charge,residual,if_pos rank] using
        fixed_gap_second_maximum_split (core (profile a)) ((R a).sum z) (z (q a))
    · have card : (R a).card ≤ 1 := by omega
      have weights : (R a).sum z ≤ 1 := by
        calc
          _ ≤ ∑ _p ∈ R a, (1:ℝ) := sum_le_sum (fun p hp =>
            (price p (mem_filter.mp (mem_filter.mp hp).1).1).2)
          _ = ((R a).card:ℝ) := by simp
          _ ≤ 1 := by exact_mod_cast card
      have unsat : core (profile a) < 1 := (mem_filter.mp aT).2
      simp only [charge,residual,if_neg rank,add_zero]
      exact max_le (by linarith only [weights,unsat]) le_rfl
  have data (h : ℕ) (hh : h ∈ F) :
      0 < h ∧ (∀ p : ℕ, p.Prime → p ∣ h → p ∈ primesTo U) ∧ core h < 1 := by
    obtain ⟨a,aT,rfl⟩ := mem_image.mp hh
    have prof := slowActualProfile_spec U a (pos a (tsub aT))
    exact ⟨prof.1,prof.2.2.1,(mem_filter.mp aT).2⟩
  have exactProfile (X : Finset ℕ) (xp : ∀ b ∈ X, 0 < b)
      (h : ℕ) (hh : h ∈ F) (b : ℕ) (bh : b ∈ S X h) : profile b=h := by
    obtain ⟨bx,hd,clean⟩ := mem_filter.mp bh
    exact (slow_exact_profile_partition U b (xp b bx)).unique
      (slowActualProfile_spec U b (xp b bx))
      ⟨(data h hh).1,hd,(data h hh).2.1,clean⟩
  have ipos (b : ℕ) (bw : b ∈ window s M) : 0 < b :=
    (Nat.zero_le s).trans_lt (mem_Ioc.mp bw).1
  have cover : F.biUnion (S T)=T := by
    apply Subset.antisymm
    · intro a aa
      obtain ⟨h,hh,ah⟩ := mem_biUnion.mp aa
      exact (mem_filter.mp ah).1
    · intro a aT
      have prof := slowActualProfile_spec U a (pos a (tsub aT))
      exact mem_biUnion.mpr ⟨profile a,mem_image.mpr ⟨a,aT,rfl⟩,
        mem_filter.mpr ⟨aT,prof.2.1,prof.2.2.2⟩⟩
  have dis (X : Finset ℕ) (xp : ∀ b ∈ X, 0 < b) :
      Set.PairwiseDisjoint (↑F : Set ℕ) (S X) := by
    intro h hh k hk different
    apply disjoint_left.mpr
    intro b bh bk
    exact different ((exactProfile X xp h hh b bh).symm.trans
      (exactProfile X xp k hk b bk))
  have pay (h : ℕ) (hh : h ∈ F) :
      (∑ a ∈ S T h, charge a) ≤
        (1+4*ε)*(∑ b ∈ S (window s M) h, max (Z b-1) 0) := by
    let B := (S T h).filter (fun a => 2 ≤ (R a).card)
    let Q := B.image q
    have bT : B ⊆ T := (filter_subset _ _).trans (filter_subset _ _)
    have bD : B ⊆ D := bT.trans tsub
    have rowEq (a : ℕ) (ab : a ∈ B) : profile a=h :=
      exactProfile T (fun a aT => pos a (tsub aT)) h hh a (mem_filter.mp ab).1
    have qspec (p : ℕ) (pq : p ∈ Q) : p ∈ P := by
      obtain ⟨a,ab,rfl⟩ := mem_image.mp pq
      exact (mem_filter.mp (qp a (mem_filter.mp ab).2)).1
    have cleanQ (p : ℕ) (pq : p ∈ Q) : ∀ r ∈ primesTo U, ¬r ∣ 1*p := by
      intro r ru rd
      rw [one_mul] at rd
      have eq := (Nat.prime_dvd_prime_iff_eq (mem_filter.mp ru).2 (pr p (qspec p pq))).mp rd
      have smallr := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ru).1)
      have largep := (mem_filter.mp (qspec p pq)).2.1
      omega
    have assigned (a : ℕ) (ab : a ∈ B) :
        q a ∈ Q ∧ h*(1*q a) ∣ a ∧ ∀ p ∈ primesTo U, ¬p ∣ a/h := by
      have prof := slowActualProfile_spec U a (pos a (bD ab))
      have qa := qp a (mem_filter.mp ab).2
      have div : q a ∣ a/profile a :=
        (slow_actual_external_profile_dvd M U a (q a) (pos a (bD ab))
          (ps (mem_filter.mp qa).1)).mp (mem_filter.mp qa).2
      have prod : h*(1*q a) ∣ a := by
        rw [one_mul,← rowEq a ab]
        have d := Nat.mul_dvd_mul_left (profile a) div
        have profileDiv : profile a ∣ a := prof.2.1
        rwa [Nat.mul_div_cancel' profileDiv] at d
      exact ⟨mem_image.mpr ⟨a,ab,rfl⟩,prod,by
        rw [← rowEq a ab]
        exact prof.2.2.2⟩
    have length (p : ℕ) (pq : p ∈ Q) :
        Real.exp (200*ell*Real.log (U:ℝ)) ≤ (M:ℝ)/↑(h*(1*p)) := by
      obtain ⟨a,ab,rfl⟩ := mem_image.mp pq
      let V := R a
      let p₁ := V.sup id
      have rank : 2 ≤ V.card := (mem_filter.mp ab).2
      have first : p₁ ∈ V := slow_inverse_bank_sup_mem V (card_pos.mp (by omega))
      have second : q a ∈ V.erase p₁ := slow_inverse_bank_sup_mem _ (card_pos.mp (by
        rw [card_erase_of_mem first]
        omega))
      have bound₁ : q a ≤ p₁ := le_sup (f:=id) (mem_of_mem_erase second)
      have restpos : 0 < (V.erase p₁).prod id := prod_pos (fun r rr =>
        (pr r (mem_filter.mp (mem_of_mem_erase rr)).1).pos)
      have bound₂ : q a ≤ (V.erase p₁).prod id :=
        Nat.le_of_dvd restpos (dvd_prod_of_mem id second)
      have square : (q a)^2 ≤ V.prod id := by
        calc
          _ = (q a)*(q a) := by ring
          _ ≤ (V.erase p₁).prod id*p₁ := Nat.mul_le_mul bound₂ bound₁
          _ = V.prod id := prod_erase_mul V id first
      have prof := slowActualProfile_spec U a (pos a (bD ab))
      have quotientpos : a/profile a ≠ 0 := by
        intro zero
        have eq := Nat.div_mul_cancel prof.2.1
        rw [zero,zero_mul] at eq
        exact (pos a (bD ab)).ne' eq.symm
      have sub : V ⊆ (a/profile a).primeFactors := by
        intro r rv
        have rp := (mem_filter.mp rv).1
        exact Nat.mem_primeFactors.mpr ⟨pr r rp,
          (slow_actual_external_profile_dvd M U a r (pos a (bD ab)) (ps rp)).mp
            (mem_filter.mp rv).2,quotientpos⟩
      have div : V.prod id ∣ a/profile a :=
        (prod_dvd_prod_of_subset V (a/profile a).primeFactors id sub).trans
          (by simpa using Nat.prod_primeFactors_dvd (a/profile a))
      have fit : h*1*(q a)^2 ≤ M := by
        have sq := square.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero quotientpos) div)
        have scaled := Nat.mul_le_mul_left (profile a) sq
        rw [Nat.mul_div_cancel' prof.2.1,rowEq a ab] at scaled
        have aM : a ≤ M := by simpa only [zero_add] using (mem_Ioc.mp (src (bD ab))).2
        simpa only [mul_one] using scaled.trans aM
      have longh : Real.exp (200*ell*Real.log (U:ℝ))^2 ≤ (M:ℝ)/↑(h*1) := by
        have la : Real.exp (200*ell*Real.log (U:ℝ))^2 ≤ (M:ℝ)/↑(profile a) :=
          long a (bD ab)
        rw [rowEq a ab] at la
        simpa only [mul_one] using la
      exact (slow_boundary_second_label_quotient M h 1 (q a) (Real.exp (200*ell*Real.log (U:ℝ)))
        (data h hh).1 (by decide) (pr _ (qspec _ (mem_image.mpr ⟨a,ab,rfl⟩))).pos
        fit (Real.exp_pos _).le longh).2
    have cn : 0 ≤ core h := by
      change 0 ≤ ∑ p ∈ primesTo U, min (z p*(h.factorization p:ℝ)) 1
      apply sum_nonneg
      intro p pu
      have pm : p ∈ primesTo M := mem_filter.mpr
        ⟨mem_range.mpr (by have lt := mem_range.mp (mem_filter.mp pu).1; omega),
          (mem_filter.mp pu).2⟩
      exact le_min (mul_nonneg (price p pm).1 (Nat.cast_nonneg _)) zero_le_one
    have paid := slow_unsaturated_boundary_payment B Q ∅ s M h 1 U ell (core h) z Z q
      (data h hh).1 (by decide) hu vl el cn (data h hh).2.2.le
      (fun p pq => (price p (mem_filter.mp (qspec p pq)).1).1)
      (bD.trans src) assigned cleanQ length (by simp) (by simpa [ε,reciprocalMass] using small)
      (by
        intro b bi
        have bw : b ∈ window s M := by simpa using (mem_filter.mp (mem_filter.mp bi).1).1
        have bh : b ∈ S (window s M) h := by
          exact mem_filter.mpr ⟨bw,by simpa only [one_mul,mul_one] using (mem_filter.mp (mem_filter.mp bi).1).2⟩
        have eq := exactProfile (window s M) ipos h hh b bh
        have subQ : Q ⊆ (primesTo M).filter (fun p => U < p) := fun p pq => ps (qspec p pq)
        have low := (slow_actual_profile_load M U b Q z um (ipos b bw) price subQ).1
        change core (profile b)+(Q.filter (· ∣ b)).sum z ≤ Z b at low
        rwa [eq] at low)
    have source : (∑ a ∈ S T h, charge a) =
        ∑ a ∈ B, max (core h+z (q a)-1) 0 := by
      change (∑ a ∈ S T h, if 2 ≤ (R a).card then
        max (core (profile a)+z (q a)-1) 0 else 0) =
          ∑ a ∈ (S T h).filter (fun a => 2 ≤ (R a).card), max (core h+z (q a)-1) 0
      conv_rhs => rw [sum_filter]
      apply sum_congr rfl
      intro a aT
      rw [exactProfile T (fun a aT => pos a (tsub aT)) h hh a aT]
    rw [source]
    simpa [S,ε,reciprocalMass] using paid
  have sourceSum : (∑ h ∈ F, ∑ a ∈ S T h, charge a) = ∑ a ∈ T, charge a := by
    rw [← sum_biUnion (dis T (fun a aT => pos a (tsub aT))),cover]
  have target : (∑ h ∈ F, ∑ b ∈ S (window s M) h, max (Z b-1) 0) ≤
      ∑ b ∈ Iu, max (Z b-1) 0 := by
    rw [← sum_biUnion (dis (window s M) ipos)]
    apply sum_le_sum_of_subset_of_nonneg
    · intro b bi
      obtain ⟨h,hh,bh⟩ := mem_biUnion.mp bi
      refine mem_filter.mpr ⟨(mem_filter.mp bh).1,?_⟩
      rw [exactProfile (window s M) ipos h hh b bh]
      exact (data h hh).2.2
    · intro b _ _
      exact le_max_right _ _
  have en : 0 ≤ ε := by dsimp only [ε]; positivity
  have allPaid : (∑ a ∈ T, charge a) ≤ (1+4*ε)*(∑ b ∈ Iu, max (Z b-1) 0) := by
    have paid := sum_le_sum pay
    rw [sourceSum,← mul_sum] at paid
    exact paid.trans (mul_le_mul_of_nonneg_left target (by linarith only [en]))
  calc
    _ ≤ ∑ a ∈ T, (charge a+residual a) := sum_le_sum point
    _ = (∑ a ∈ T, charge a)+(∑ a ∈ T, residual a) := sum_add_distrib
    _ ≤ _ := add_le_add_right allPaid _

/-- §10 (14), before specializing U and taking the two ordered limits.
All deletion errors are the actual source-retention estimates. -/
theorem slow_actual_inverse_global
    (s M U : ℕ) (A : Finset ℕ) (ell : ℝ) (z : ℕ → ℝ)
    (mp : 0 < M) (hu : 2 ≤ U) (um : U ≤ M)
    (vl : 20 ≤ Real.log (U:ℝ)) (el : 21 ≤ ell)
    (src : A ⊆ window 0 M) (half : 2*A.card ≤ M) (ne : A.Nonempty)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1)
    (good : 0 ≤ objective A (window s M) (slowActualLoad M z)) :
    let profile := slowActualProfile U
    let core := slowActualLoad U z
    let Z := slowActualLoad M z
    let D := A.filter (fun a => (profile a)^2 ≤ M ∧
      ∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a)
    let P := (primesTo M).filter (fun p => U < p ∧ 0 < z p)
    let R := fun a => P.filter (· ∣ a)
    let q := fun a => ((R a).erase ((R a).sup id)).sup id
    let T := D.filter (fun a => core (profile a) < 1)
    let ε := 5*Real.exp (9/10)*Real.exp (-90*ell)
    let L := Real.log (M:ℝ)/(2*Real.log (U:ℝ))
    let budget := (A.card:ℝ)*(Real.exp 1*8+Real.log ((M:ℝ)/A.card))
    let loss := (M:ℝ)/U*(Real.exp 1*8+Real.log (U:ℝ)+1)+
      (M:ℝ)*Real.exp (8*Real.exp 1-L)*(L+1)
    ε ≤ 1/2 →
    (∀ a ∈ D, Real.exp (200*ell*Real.log (U:ℝ))^2 ≤ (M:ℝ)/profile a) →
    objective A (window s M) Z ≤ 2*(A.card:ℝ)+
      (∑ a ∈ T, if 2 ≤ (R a).card then max ((R a).sum z-z (q a)-1) 0 else 0)+
        8*ε*budget+loss := by
  classical
  intro profile core Z D P R q T ε L budget loss small long
  let S := D.filter (fun a => 1 ≤ core (profile a))
  let Is := (window s M).filter (fun b => 1 ≤ core (profile b))
  let Iu := (window s M).filter (fun b => core (profile b) < 1)
  let residual := ∑ a ∈ T, if 2 ≤ (R a).card then max ((R a).sum z-z (q a)-1) 0 else 0
  have sub : D ⊆ A := filter_subset _ _
  have sf (a : ℕ) (ad : a ∈ D) : ∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a :=
    (mem_filter.mp ad).2.2
  have retention := slow_actual_source_retention s M U A z mp (by omega) vl src half ne price good
  have deleted : (∑ a ∈ A\D, Z a) ≤ loss := retention.1
  have entropy : (∑ b ∈ window s M, max (Z b-1) 0) ≤ budget := retention.2.2
  have sat : (∑ a ∈ S, Z a)-(∑ b ∈ Is, max (Z b-1) 0) ≤
      2*(S.card:ℝ)+4*ε*budget :=
    slow_actual_saturated_source_payment s M U A D ell z src sub half ne hu um vl el
      price sf long good
  have unsat : (∑ a ∈ T, max (Z a-2) 0) ≤
      (1+4*ε)*(∑ b ∈ Iu, max (Z b-1) 0)+residual :=
    slow_actual_inverse_unsaturated_banks s M U D ell z (sub.trans src) hu um vl el
      price sf long small
  have sourceSplit : S∪T=D := by
    ext a
    constructor
    · intro aa
      rcases mem_union.mp aa with aa|aa
      · exact (mem_filter.mp aa).1
      · exact (mem_filter.mp aa).1
    · intro aa
      by_cases high : 1 ≤ core (profile a)
      · exact mem_union_left _ (mem_filter.mpr ⟨aa,high⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨aa,lt_of_not_ge high⟩)
  have sourceDis : Disjoint S T := by
    apply disjoint_left.mpr
    intro a aS aT
    exact (not_lt_of_ge (mem_filter.mp aS).2) (mem_filter.mp aT).2
  have targetDis : Disjoint Is Iu := by
    apply disjoint_left.mpr
    intro b bs bu
    exact (not_lt_of_ge (mem_filter.mp bs).2) (mem_filter.mp bu).2
  have target : (∑ b ∈ Is, max (Z b-1) 0)+(∑ b ∈ Iu, max (Z b-1) 0) ≤
      ∑ b ∈ window s M, max (Z b-1) 0 := by
    rw [← sum_union targetDis]
    exact sum_le_sum_of_subset_of_nonneg
      (union_subset (filter_subset _ _) (filter_subset _ _)) (fun _ _ _ => le_max_right _ _)
  have unsatBudget : (∑ b ∈ Iu, max (Z b-1) 0) ≤ budget :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => le_max_right _ _)).trans entropy
  have en : 0 ≤ ε := by dsimp only [ε]; positivity
  have error := mul_le_mul_of_nonneg_left unsatBudget
    (show 0 ≤ 4*ε by positivity)
  have rows : (∑ a ∈ T, Z a) ≤ 2*(T.card:ℝ)+(∑ a ∈ T, max (Z a-2) 0) := by
    calc
      _ ≤ ∑ a ∈ T, (2+max (Z a-2) 0) := sum_le_sum (fun a _ =>
        by linarith only [le_max_left (Z a-2) (0:ℝ)])
      _ = _ := by rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (T.card:ℝ)]
  have count : (S.card:ℝ)+T.card ≤ A.card := by
    have bound := card_le_card sub
    rw [← sourceSplit,card_union_of_disjoint sourceDis] at bound
    exact_mod_cast bound
  have countPrice := mul_le_mul_of_nonneg_left count (show (0:ℝ) ≤ 2 by norm_num)
  have nonneg (a : ℕ) (_ad : a ∈ D) : 0 ≤ Z a := by
    change 0 ≤ ∑ p ∈ primesTo M, min (z p*(a.factorization p:ℝ)) 1
    exact sum_nonneg (fun p pm => le_min
      (mul_nonneg (price p pm).1 (Nat.cast_nonneg _)) zero_le_one)
  have restored := objective_le_objective_add_deleted A D (window s M) Z nonneg
  unfold objective at restored ⊢
  have sumD : (∑ a ∈ D, Z a) = (∑ a ∈ S, Z a)+(∑ a ∈ T, Z a) := by
    rw [← sourceSplit,sum_union sourceDis]
  rw [sumD] at restored
  change _ ≤ 2*(A.card:ℝ)+residual+8*ε*budget+loss
  linarith only [restored,deleted,sat,unsat,target,error,rows,countPrice]

end
end Erdos708
