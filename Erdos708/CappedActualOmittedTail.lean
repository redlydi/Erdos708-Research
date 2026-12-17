import Erdos708.CappedActualRootGeometry
namespace Erdos708
open Finset
/-- §7: exact omitted atoms enlarge the source divisor without changing its old exponents. -/
theorem capped_actual_exact_bank_extend_omitted (s M k U b : ℕ)
    (D : Finset (ℕ × ℕ)) (kp : 0 < k) (hb : b ∈ cappedActualExactBank s M k U)
    (atoms : D ⊆ cappedActualAtoms M b)
    (omitted : ∀ a ∈ D, U < a.1 ∧ ¬a.1 ∣ k) :
    b ∈ cappedActualExactBank s M (k*D.prod cappedActualAtomValue) U := by
  classical
  have fact (a : ℕ × ℕ) (ha : a ∈ D) := (mem_cappedActualAtoms M b a).mp (atoms ha)
  have apr (a : ℕ × ℕ) (ha : a ∈ D) := (mem_filter.mp (fact a ha).1).2
  have inj : Set.InjOn Prod.fst (↑D : Set (ℕ × ℕ)) := by
    intro a ha e he eq
    change a.1 = e.1 at eq
    apply Prod.ext eq
    rw [← (fact a ha).2.2, ← (fact e he).2.2,eq]
  let d := D.prod cappedActualAtomValue
  have dp : 0 < d := prod_pos (fun a ha => pow_pos (apr a ha).pos _)
  have kdp := Nat.mul_pos kp dp
  obtain ⟨bw,kb,vals⟩ := (capped_actual_exact_bank_mem_factorization s M k U b kp).mp hb
  have bp : 0 < b := by have := (mem_Ioc.mp bw).1; omega
  have dmul (p : ℕ) : (k*d).factorization p = k.factorization p + d.factorization p := by
    rw [Nat.factorization_mul kp.ne' dp.ne', Finsupp.add_apply]
  have yes (p : ℕ) (a : ℕ × ℕ) (ha : a ∈ D) (eq : a.1 = p) :
      (k*d).factorization p = b.factorization p := by
    rw [← eq, dmul, Nat.factorization_eq_zero_of_not_dvd (omitted a ha).2, zero_add,
      capped_actual_atom_product_valuation D a apr inj ha, (fact a ha).2.2]
  have no (p : ℕ) (ha : ¬∃ a ∈ D, a.1 = p) :
      (k*d).factorization p = k.factorization p := by
    rw [dmul,capped_actual_atom_product_valuation_absent D p apr (fun a h eq => ha ⟨a,h,eq⟩),add_zero]
  have kdb : k*d ∣ b := by
    apply (Nat.factorization_le_iff_dvd kdp.ne' bp.ne').mp
    intro p
    by_cases h : ∃ a ∈ D, a.1 = p
    · obtain ⟨a,ha,eq⟩ := h
      rw [yes p a ha eq]
    · rw [no p h]
      exact (Nat.factorization_le_iff_dvd kp.ne' bp.ne').mpr kb p
  apply (capped_actual_exact_bank_mem_factorization s M (k*d) U b kdp).mpr
  refine ⟨bw,kdb,fun p pp pd => ?_⟩
  by_cases h : ∃ a ∈ D, a.1 = p
  · obtain ⟨a,ha,eq⟩ := h
    exact (yes p a ha eq).symm
  · rw [no p h]
    apply vals p pp
    rcases pd with pd | ps
    · rcases pp.dvd_mul.mp pd with pk | pd
      · exact Or.inl pk
      · have cnt := pp.factorization_pos_of_dvd dp.ne' pd
        rw [capped_actual_atom_product_valuation_absent D p apr (fun a ha eq => h ⟨a,ha,eq⟩)] at cnt
        omega
    · exact Or.inr ps
/-- §7: count a fixed exact source label with an omitted full-atom tail; a
remaining atom ensures each included bank qualifies for the short-window sieve. -/
theorem capped_actual_omitted_tail_selberg_sum (M k U j : ℕ)
    (R : Finset ℕ) (P : Finset (ℕ × ℕ)) (kp : 0 < k) (hu : 2 ≤ U)
    (rows : R ⊆ cappedActualExactBank 0 M k U)
    (witness : ∀ b ∈ R, ∃ D ∈ P.powersetCard j, ∃ a : ℕ × ℕ, a ∉ D ∧
      insert a D ⊆ cappedActualAtoms M b ∧
      (∀ e ∈ insert a D, U < e.1 ∧ ¬e.1 ∣ k)) :
    let V := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
    let C := Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
    (R.card:ℝ) ≤ 72*C*((M:ℝ)/k*V) *
      ∑ D ∈ P.powersetCard j, 1/((D.prod cappedActualAtomValue:ℕ):ℝ) := by
  classical
  intro V C
  let d (D : Finset (ℕ × ℕ)) := D.prod cappedActualAtomValue
  let G := (P.powersetCard j).filter (fun D => 0 < k*d D ∧ U*(k*d D) ≤ M)
  let B (D : Finset (ℕ × ℕ)) := cappedActualExactBank 0 M (k*d D) U
  have sub : R ⊆ G.biUnion B := by
    intro b hb
    obtain ⟨D,hD,a,an,atms,om⟩ := witness b hb
    have old := rows hb
    have blue := capped_actual_exact_bank_extend_omitted 0 M k U b D kp old
      (fun e he => atms (mem_insert_of_mem he)) (fun e he => om e (mem_insert_of_mem he))
    have full := capped_actual_exact_bank_extend_omitted 0 M k U b (insert a D) kp old atms om
    have ap := (mem_cappedActualAtoms M b a).mp (atms (mem_insert_self _ _))
    have apr := (mem_filter.mp ap.1).2
    have av : U ≤ cappedActualAtomValue a := (le_of_lt (om a (mem_insert_self _ _)).1).trans
      (Nat.le_pow (Nat.one_le_iff_ne_zero.mpr ap.2.1.ne'))
    have dp : 0 < d D := prod_pos (fun e he =>
      pow_pos ((mem_filter.mp ((mem_cappedActualAtoms M b e).mp
        (atms (mem_insert_of_mem he))).1).2.pos) _)
    have cap : U*(k*d D) ≤ M := by
      have ft := (capped_actual_exact_bank_mem_factorization 0 M _ U b
        (Nat.mul_pos kp (prod_pos (fun e he =>
          pow_pos ((mem_filter.mp ((mem_cappedActualAtoms M b e).mp (atms he)).1).2.pos) _)))).mp full
      have bounds := mem_Ioc.mp ft.1
      rw [prod_insert an, ← mul_left_comm] at ft
      exact (Nat.mul_le_mul_right _ av).trans ((Nat.le_of_dvd bounds.1 ft.2.1).trans (by simpa using bounds.2))
    exact mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨hD,Nat.mul_pos kp dp,cap⟩,blue⟩
  have cnt : (R.card:ℝ) ≤ ∑ D ∈ G, ((B D).card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans card_biUnion_le
  have v0 : 0 ≤ V := by
    apply prod_nonneg
    intro p hp
    have pp := (mem_filter.mp hp).2
    have po : (1:ℝ) ≤ p := by exact_mod_cast pp.one_lt.le
    have pp0 : (0:ℝ) < p := by positivity
    rw [sub_nonneg,div_le_iff₀ pp0,one_mul]
    exact po
  have K0 : 0 ≤ 72*C*((M:ℝ)/k*V) := by positivity
  calc
    _ ≤ ∑ D ∈ G, ((B D).card:ℝ) := cnt
    _ ≤ ∑ D ∈ G, (72*C*((M:ℝ)/k*V)) * (1/((d D:ℕ):ℝ)) := by
      apply sum_le_sum
      intro D hD
      obtain ⟨_,pos,cap⟩ := mem_filter.mp hD
      have posR : (0:ℝ) < (↑(k*d D):ℝ) := by exact_mod_cast pos
      have len : (U:ℝ) ≤ (M:ℝ)/(↑(k*d D):ℝ) :=
        (le_div_iff₀ posR).mpr (by exact_mod_cast cap)
      refine (capped_actual_exact_bank_selberg_upper 0 M (k*d D) U pos hu len).trans_eq ?_
      change 72*C*((M:ℝ)/(↑(k*d D):ℝ)*V) = _
      rw [Nat.cast_mul,div_mul_eq_div_div]
      ring
    _ = (72*C*((M:ℝ)/k*V)) * ∑ D ∈ G, 1/((d D:ℕ):ℝ) := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)) K0
private theorem capped_actual_ordered_mask_sum {α : Type*} [DecidableEq α] (P : Finset α) (j : ℕ)
    (a : Finset α → ℝ) :
    (∑ q : Fin j → P,
      if Function.Injective q then a (univ.image (fun i => (q i).val)) else 0) =
      (j.factorial:ℝ)*(∑ D ∈ P.powersetCard j, a D) := by
  classical
  let Q := (univ : Finset (Fin j → P)).filter Function.Injective
  let im (q : Fin j → P) := univ.image (fun i => (q i).val)
  have maps (q : Fin j → P) (hq : q ∈ Q) : im q ∈ P.powersetCard j := by
    have qi := (mem_filter.mp hq).2
    apply mem_powersetCard.mpr
    constructor
    · intro p hp
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      exact (q i).property
    · dsimp [im]
      have qi' : Function.Injective (fun i : Fin j => (q i).val) := fun _ _ h => qi (Subtype.ext h)
      rw [card_image_of_injective _ qi']
      simp
  have fiber (D : Finset α) (hd : D ∈ P.powersetCard j) :
      (Q.filter (fun q => im q = D)).card = j.factorial := by
    obtain ⟨ds,dc⟩ := mem_powersetCard.mp hd
    let T := Q.filter (fun q => im q = D)
    have qi (q : T) : Function.Injective q.val :=
      (mem_filter.mp (mem_filter.mp q.property).1).2
    have qe (q : T) : im q.val = D := (mem_filter.mp q.property).2
    let forward (q : T) : Fin j ≃ D := Equiv.ofBijective
      (fun i => ⟨(q.val i).val, by
        rw [← qe q]
        exact mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩)
      ⟨by
        intro i k h
        exact qi q (Subtype.ext (congrArg (fun p : D => p.val) h)), by
        intro p
        have hp : p.val ∈ im q.val := (qe q).symm ▸ p.property
        obtain ⟨i,_,hi⟩ := mem_image.mp hp
        exact ⟨i,Subtype.ext hi⟩⟩
    let r (e : Fin j ≃ D) : Fin j → P := fun i => ⟨(e i).val,ds (e i).property⟩
    have ri (e : Fin j ≃ D) : Function.Injective (r e) := by
      intro i k h
      exact e.injective (Subtype.ext (congrArg (fun p : P => p.val) h))
    have re (e : Fin j ≃ D) : im (r e) = D := by
      ext p
      constructor
      · intro hp
        obtain ⟨i,_,rfl⟩ := mem_image.mp hp
        exact (e i).property
      · intro hp
        obtain ⟨i,hi⟩ := e.surjective ⟨p,hp⟩
        exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
    let equiv : T ≃ (Fin j ≃ D) :=
      { toFun := forward
        invFun := fun e => ⟨r e,mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,ri e⟩,re e⟩⟩
        left_inv := by
          intro q
          apply Subtype.ext
          funext i
          apply Subtype.ext
          rfl
        right_inv := by
          intro e
          ext i
          rfl }
    have eqcard : Fintype.card (Fin j) = Fintype.card D := by simp [dc]
    have count := (Fintype.card_congr equiv).trans
      (Fintype.card_equiv (Fintype.equivOfCardEq eqcard))
    simpa only [Fintype.card_coe,Fintype.card_fin,T] using count
  have restrict : (∑ q : Fin j → P,
      if Function.Injective q then a (im q) else 0) = ∑ q ∈ Q, a (im q) := by
    simp only [Q,sum_filter]
  rw [restrict,← sum_fiberwise_of_maps_to maps]
  calc
    _ = ∑ D ∈ P.powersetCard j, (j.factorial:ℝ)*a D := by
      apply sum_congr rfl
      intro D hd
      calc
        _ = ∑ _q ∈ Q.filter (fun q => im q = D), a D := by
          apply sum_congr rfl
          intro q hq
          rw [(mem_filter.mp hq).2]
        _ = _ := by rw [sum_const,nsmul_eq_mul,fiber D hd]
    _ = _ := (mul_sum _ _ _).symm
/-- Nonnegative reciprocal mass may count mutually incompatible atom values:
discarding collisions bounds the unordered mass by its exponential majorant. -/
theorem capped_actual_omitted_tail_factorial {α : Type*} (P : Finset α)
    (j : ℕ) (w : α → ℝ) (hw : ∀ a ∈ P, 0 ≤ w a) :
    (∑ D ∈ P.powersetCard j, D.prod w) ≤ (∑ a ∈ P, w a)^j/(j.factorial:ℝ) := by
  classical
  have fac : (0:ℝ) < j.factorial := by positivity
  apply (le_div_iff₀ fac).mpr
  rw [mul_comm, ← capped_actual_ordered_mask_sum P j (fun D => D.prod w)]
  have total : (∑ q : Fin j → P, ∏ i, w (q i).val) = (∑ a ∈ P, w a)^j := by
    calc
      _ = ∏ _i : Fin j, ∑ a : P, w a.val := by rw [← sum_prod_piFinset, Fintype.piFinset_univ]
      _ = _ := by
        rw [prod_const,card_univ,Fintype.card_fin]
        congr 1
        exact Finset.sum_attach P w
  rw [← total]
  apply sum_le_sum
  intro q _
  by_cases h : Function.Injective q
  · have hv : Function.Injective (fun i => (q i).val) := Subtype.val_injective.comp h
    rw [if_pos h,prod_image hv.injOn]
  · rw [if_neg h]
    exact prod_nonneg (fun i _ => hw _ (q i).property)
/-- §7 high-full-rank source multiplicity: an arbitrary candidate pool with
one more actual omitted atom than the extracted rank has factorial decay. -/
theorem capped_actual_omitted_tail_selberg_factorial (M k U j : ℕ)
    (R : Finset ℕ) (P : Finset (ℕ × ℕ)) (kp : 0 < k) (hu : 2 ≤ U)
    (rows : R ⊆ cappedActualExactBank 0 M k U)
    (witness : ∀ b ∈ R, ∃ D ∈ P.powersetCard j, ∃ a : ℕ × ℕ, a ∉ D ∧
      insert a D ⊆ cappedActualAtoms M b ∧
      (∀ e ∈ insert a D, U < e.1 ∧ ¬e.1 ∣ k)) :
    let V := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
    let C := Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
    let μ := ∑ e ∈ P, 1/(cappedActualAtomValue e:ℝ)
    (R.card:ℝ) ≤ 72*C*((M:ℝ)/k*V)*(μ^j/(j.factorial:ℝ)) := by
  classical
  intro V C μ
  have v0 : 0 ≤ V := by
    apply prod_nonneg
    intro p hp
    have pp := (mem_filter.mp hp).2
    have po : (1:ℝ) ≤ p := by exact_mod_cast pp.one_lt.le
    have pp0 : (0:ℝ) < p := by positivity
    rw [sub_nonneg,div_le_iff₀ pp0,one_mul]
    exact po
  have s := capped_actual_omitted_tail_selberg_sum M k U j R P kp hu rows witness
  refine s.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have eq (D : Finset (ℕ × ℕ)) :
      1/((D.prod cappedActualAtomValue:ℕ):ℝ) =
        ∏ e ∈ D, 1/(cappedActualAtomValue e:ℝ) := by
    rw [Nat.cast_prod]; simp only [one_div,prod_inv_distrib]
  simp_rw [eq]
  exact capped_actual_omitted_tail_factorial P j _ (fun _ _ => by positivity)
end Erdos708
