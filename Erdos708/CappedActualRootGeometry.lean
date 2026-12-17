import Erdos708.CappedActualPredecessor
import Erdos708.AnchorFamilies
namespace Erdos708
open Finset
theorem capped_actual_exact_bank_mem_factorization (s M k U b : ℕ) (kp : 0 < k) :
    b ∈ cappedActualExactBank s M k U ↔ b ∈ window s M ∧ k ∣ b ∧
      ∀ p : ℕ, p.Prime → (p ∣ k ∨ p ∈ primesTo U) → b.factorization p = k.factorization p := by
  constructor
  · intro hb
    obtain ⟨bw,kb,_,clean⟩ := mem_filter.mp hb
    refine ⟨bw,kb,fun p pp h => ?_⟩
    rcases h with pk | small
    · exact capped_actual_exact_bank_valuation s M k U b p kp pp pk hb
    · have hq := Nat.factorization_eq_zero_of_not_dvd (clean p small)
      have bp : 0 < b := by have := (mem_Ioc.mp bw).1; omega
      have qn := (Nat.div_pos (Nat.le_of_dvd bp kb) kp).ne'
      have eq := Nat.factorization_mul qn kp.ne'
      rw [Nat.div_mul_cancel kb] at eq
      rw [eq,Finsupp.add_apply,hq,zero_add]
  · rintro ⟨bw,kb,vals⟩
    have bp : 0 < b := by have := (mem_Ioc.mp bw).1; omega
    have qn := (Nat.div_pos (Nat.le_of_dvd bp kb) kp).ne'
    have nz (p : ℕ) (pp : p.Prime) (hp : p ∣ k ∨ p ∈ primesTo U) :
        ¬p ∣ b/k := by
      rw [pp.dvd_iff_one_le_factorization qn,Nat.factorization_div kb,
        Finsupp.tsub_apply,vals p pp hp]
      omega
    refine mem_filter.mpr ⟨bw,kb, ?_, fun p hp => nz p (mem_filter.mp hp).2 (Or.inr hp)⟩
    by_contra hn
    obtain ⟨p,pp,pk,pq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact nz p pp (Or.inl pk) pq

theorem capped_actual_exact_bank_intersection (s M k l U : ℕ)
    (kp : 0 < k) (lp : 0 < l)
    (sameSmall : ∀ p ∈ primesTo U, k.factorization p = l.factorization p)
    (compat : ∀ p : ℕ, p.Prime → p ∣ k → p ∣ l →
      k.factorization p = l.factorization p) :
    cappedActualExactBank s M k U ∩ cappedActualExactBank s M l U =
      cappedActualExactBank s M (k.lcm l) U := by
  have Kp := Nat.lcm_pos kp lp
  have dkl := Nat.dvd_lcm_left k l
  have dll := Nat.dvd_lcm_right k l
  have maxval (p : ℕ) : (k.lcm l).factorization p =
      max (k.factorization p) (l.factorization p) := by
    rw [Nat.factorization_lcm kp.ne' lp.ne',Finsupp.sup_apply]
  have dOr (p : ℕ) (pp : p.Prime) (hp : p ∣ k.lcm l) : p ∣ k ∨ p ∣ l := by
    have h := pp.factorization_pos_of_dvd Kp.ne' hp
    rw [maxval] at h
    rcases lt_max_iff.mp h with h | h
    · exact Or.inl ((pp.dvd_iff_one_le_factorization kp.ne').mpr h)
    · exact Or.inr ((pp.dvd_iff_one_le_factorization lp.ne').mpr h)
  have fkle (p : ℕ) (pp : p.Prime) (hp : p ∣ k) : l.factorization p ≤ k.factorization p := by
    by_cases h : p ∣ l
    · rw [compat p pp hp h]
    · rw [Nat.factorization_eq_zero_of_not_dvd h]
      omega
  have flle (p : ℕ) (pp : p.Prime) (hp : p ∣ l) : k.factorization p ≤ l.factorization p := by
    by_cases h : p ∣ k
    · rw [compat p pp h hp]
    · rw [Nat.factorization_eq_zero_of_not_dvd h]
      omega
  ext b
  simp only [mem_inter,capped_actual_exact_bank_mem_factorization s M k U b kp,
    capped_actual_exact_bank_mem_factorization s M l U b lp,
    capped_actual_exact_bank_mem_factorization s M (k.lcm l) U b Kp]
  constructor
  · rintro ⟨⟨bw,kb,kv⟩,⟨_,lb,lv⟩⟩
    refine ⟨bw,Nat.lcm_dvd kb lb, fun p pp h => ?_⟩
    rcases h with h | small
    · rcases dOr p pp h with pk | pl
      · rw [maxval,max_eq_left (fkle p pp pk)]
        exact kv p pp (Or.inl pk)
      · rw [maxval,max_eq_right (flle p pp pl)]
        exact lv p pp (Or.inl pl)
    · rw [maxval,← kv p pp (Or.inr small),← lv p pp (Or.inr small),max_self]
  · rintro ⟨bw,Kb,Kv⟩
    refine ⟨⟨bw,dkl.trans Kb,fun p pp hp => ?_⟩,⟨bw,dll.trans Kb,fun p pp hp => ?_⟩⟩
    · have eq := Kv p pp (hp.imp (fun d => d.trans dkl) id)
      rcases hp with pk | small
      · rwa [maxval,max_eq_left (fkle p pp pk)] at eq
      · rwa [maxval,← sameSmall p small,max_self] at eq
    · have eq := Kv p pp (hp.imp (fun d => d.trans dll) id)
      rcases hp with pl | small
      · rwa [maxval,max_eq_right (flle p pp pl)] at eq
      · rwa [maxval,sameSmall p small,max_self] at eq
theorem capped_actual_lcm_atom_products (D E : Finset (ℕ × ℕ))
    (pr : ∀ u ∈ D ∪ E, u.1.Prime)
    (compatible : Set.InjOn Prod.fst (↑(D ∪ E) : Set (ℕ × ℕ))) :
    (D.prod cappedActualAtomValue).lcm (E.prod cappedActualAtomValue) =
      (D ∪ E).prod cappedActualAtomValue := by
  classical
  let v := cappedActualAtomValue
  let X := E \ D
  have sep : Disjoint D X := disjoint_sdiff
  have pd (a : ℕ × ℕ) (ad : a ∈ D) : a.1.Prime := pr a (mem_union_left _ ad)
  have pe (a : ℕ × ℕ) (ae : a ∈ X) : a.1.Prime :=
    pr a (mem_union_right _ (mem_sdiff.mp ae).1)
  have cop : (D.prod v).Coprime (X.prod v) := by
    refine Nat.coprime_prod_left_iff.mpr fun a ad => Nat.coprime_prod_right_iff.mpr fun b be => ?_
    have h : a.1 ≠ b.1 := by
      intro eq
      have ab := compatible (mem_union_left _ ad) (mem_union_right _ (mem_sdiff.mp be).1) eq
      exact (mem_sdiff.mp be).2 (ab ▸ ad)
    have h' : a.1.Coprime b.1 :=
      (pd a ad).coprime_iff_not_dvd.mpr (fun x => h ((Nat.prime_dvd_prime_iff_eq (pd a ad) (pe b be)).mp x))
    exact (h'.pow_left _).pow_right _
  have unionEq : D ∪ E = D ∪ X := by exact union_sdiff_self_eq_union.symm
  change _ = (D ∪ E).prod v
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd (prod_dvd_prod_of_subset D (D ∪ E) v subset_union_left)
      (prod_dvd_prod_of_subset E (D ∪ E) v subset_union_right)
  · rw [unionEq,prod_union sep]
    exact cop.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_left _ _)
      ((prod_dvd_prod_of_subset X E v sdiff_subset).trans (Nat.dvd_lcm_right _ _))
theorem capped_actual_compatible_atom_lcm_sum (P D : Finset (ℕ × ℕ)) (F : Finset (Finset (ℕ × ℕ)))
    (primes : ∀ u ∈ P, u.1.Prime) (base : D ⊆ P) (support : ∀ E ∈ F, E ⊆ P)
    (compatible : ∀ E ∈ F, Set.InjOn Prod.fst (↑(D ∪ E) : Set (ℕ × ℕ))) :
    (∑ E ∈ F, 1/(((D.prod cappedActualAtomValue).lcm (E.prod cappedActualAtomValue) : ℕ) : ℝ)) ≤
      (2 : ℝ)^D.card*Real.exp (∑ p ∈ P, (1 : ℝ)/cappedActualAtomValue p)/(D.prod cappedActualAtomValue : ℕ) := by
  classical
  let f := fun E : Finset (ℕ × ℕ) => (E ∩ D,E \ D)
  let T := D.powerset ×ˢ (P \ D).powerset
  let w := fun a : Finset (ℕ × ℕ) × Finset (ℕ × ℕ) => 1/(((D.prod cappedActualAtomValue)*(a.2.prod cappedActualAtomValue) : ℕ) : ℝ)
  have inc : F.image f ⊆ T := by
    intro a ha
    obtain ⟨E,hE,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr (fun p hp => mem_sdiff.mpr ⟨support E hE (mem_sdiff.mp hp).1,(mem_sdiff.mp hp).2⟩)⟩
  have decomp (E : Finset (ℕ × ℕ)) : (f E).1 ∪ (f E).2 = E := by
    ext p
    simp [f]
    tauto
  have injective : Set.InjOn f (↑F : Set (Finset (ℕ × ℕ))) := by
    intro E _ E' _ eq
    have h := congrArg (fun a : Finset (ℕ × ℕ) × Finset (ℕ × ℕ) => a.1 ∪ a.2) eq
    simpa [decomp] using h
  have eq (E : Finset (ℕ × ℕ)) (hE : E ∈ F) :
      1/(((D.prod cappedActualAtomValue).lcm (E.prod cappedActualAtomValue) : ℕ) : ℝ) = w (f E) := by
    rw [capped_actual_lcm_atom_products D E (fun p hp =>
      primes p ((union_subset base (support E hE)) hp)) (compatible E hE)]
    have separate : Disjoint D (E \ D) := disjoint_sdiff
    rw [← union_sdiff_self_eq_union,prod_union separate]
  have summation : (∑ E ∈ F, 1/(((D.prod cappedActualAtomValue).lcm (E.prod cappedActualAtomValue) : ℕ) : ℝ)) =
      ∑ a ∈ F.image f, w a := by
    rw [sum_image (fun _ h _ h' eq' => injective h h' eq')]
    exact sum_congr rfl eq
  rw [summation]
  refine (sum_le_sum_of_subset_of_nonneg inc (fun a _ _ => by dsimp [w]; positivity)).trans ?_
  have e : (∑ E ∈ (P \ D).powerset, (1:ℝ)/(E.prod cappedActualAtomValue : ℕ)) ≤
      Real.exp (∑ p ∈ P \ D, (1:ℝ)/cappedActualAtomValue p) := by
    have e₀ (E : Finset (ℕ × ℕ)) :
        (1:ℝ)/(E.prod cappedActualAtomValue : ℕ) = ∏ p ∈ E, (1:ℝ)/cappedActualAtomValue p := by
      rw [prod_div_distrib,prod_const_one,Nat.cast_prod]
    simp_rw [e₀]
    have h := prod_add (fun p : ℕ × ℕ => (1:ℝ)/cappedActualAtomValue p) (fun _ => (1:ℝ)) (P \ D)
    simp only [prod_const_one,mul_one] at h
    rw [← h,Real.exp_sum]
    apply prod_le_prod
    · intro p hp
      positivity
    · intro p hp
      exact Real.add_one_le_exp _
  have mass : (∑ p ∈ P \ D, (1 : ℝ)/cappedActualAtomValue p) ≤ ∑ p ∈ P, (1 : ℝ)/cappedActualAtomValue p :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)
  simp only [T,sum_product,w]
  have prodSum : (∑ E ∈ (P \ D).powerset, 1/(((D.prod cappedActualAtomValue)*(E.prod cappedActualAtomValue) : ℕ) : ℝ)) =
      (∑ E ∈ (P \ D).powerset, (1 : ℝ)/((E.prod cappedActualAtomValue : ℕ) : ℝ))/((D.prod cappedActualAtomValue : ℕ) : ℝ) := by
    simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev,← mul_assoc,one_mul,← sum_mul]
  simp_rw [prodSum]
  simp only [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact e.trans (Real.exp_le_exp.mpr mass)
theorem capped_actual_exact_bank_selberg_upper (s M k U : ℕ)
    (kp : 0 < k) (hu : 2 ≤ U) (len : (U:ℝ) ≤ (M:ℝ)/k) :
    let V := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
    let C := Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
    ((cappedActualExactBank s M k U).card:ℝ) ≤ 72*C*((M:ℝ)/k*V) := by
  intro V C
  have Kreal : (0:ℝ) < k := by exact_mod_cast kp
  have fl (x : ℕ) : ⌊(x:ℝ)/↑k⌋₊ = x/k := by
    apply le_antisymm
    · apply (Nat.le_div_iff_mul_le kp).mpr
      have b := (le_div_iff₀ Kreal).mp (Nat.floor_le
        (show 0 ≤ (x:ℝ)/↑k by positivity))
      exact_mod_cast b
    · apply Nat.le_floor
      apply (le_div_iff₀ Kreal).mpr
      exact_mod_cast Nat.div_mul_le_self x k
  have hu' : (2:ℝ) ≤ U := by exact_mod_cast hu
  have count := selberg_real_short_window ((s:ℝ)/↑k) ((M:ℝ)/↑k)
    U (by positivity) hu' len (primesTo U) (fun r rp rl =>
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.cast_le.mp rl)),rp⟩)
  rw [← add_div,← Nat.cast_add,fl,fl] at count
  rw [cappedActualExactBank,atom_exact_quotient_bank s M k (primesTo U) kp]
  have sub : siftRows (Ioc (s/k) ((s+M)/k)) (k.primeFactors ∪ primesTo U) ⊆
      siftRows (Ioc (s/k) ((s+M)/k)) (primesTo U) := by
    intro b hb
    obtain ⟨bw,clean⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨bw,fun p pp => clean p (mem_union_right _ pp)⟩
  refine (Nat.cast_le.mpr (card_le_card sub)).trans (count.trans ?_)
  have mert : 1/Real.log (U:ℝ) ≤ C*V := prime_mertens_product_lower U hu
  convert mul_le_mul_of_nonneg_left mert (show 0 ≤ 72*((M:ℝ)/↑k) by positivity) using 1 <;> ring
/-- Actual full exponents are read off the distinct-base product. -/
theorem capped_actual_atom_product_valuation (D : Finset (ℕ × ℕ)) (u : ℕ × ℕ)
    (pr : ∀ a ∈ D, a.1.Prime)
    (inj : Set.InjOn Prod.fst (↑D : Set (ℕ × ℕ))) (um : u ∈ D) :
    (D.prod cappedActualAtomValue).factorization u.1 = u.2 := by
  classical
  rw [Nat.factorization_prod (g:=cappedActualAtomValue) (fun a ha => (pow_pos (pr a ha).pos _).ne')]
  simp_rw [Finsupp.finset_sum_apply]
  rw [sum_eq_single u]
  · simp [cappedActualAtomValue, (pr u um).factorization_pow]
  · intro a ha different
    have ne : a.1 ≠ u.1 := fun e => different (inj ha um e)
    simp [cappedActualAtomValue, (pr a ha).factorization_pow, ne]
  · exact fun h => (h um).elim

theorem capped_actual_atom_product_valuation_absent (D : Finset (ℕ × ℕ)) (p : ℕ)
    (pr : ∀ a ∈ D, a.1.Prime) (absent : ∀ a ∈ D, a.1 ≠ p) :
    (D.prod cappedActualAtomValue).factorization p = 0 := by
  rw [Nat.factorization_prod (g:=cappedActualAtomValue) (fun a ha => (pow_pos (pr a ha).pos _).ne')]
  simp_rw [Finsupp.finset_sum_apply]
  apply sum_eq_zero
  intro a ha
  simp [cappedActualAtomValue, (pr a ha).factorization_pow, absent a ha]
/-- §6: compatible selected full-atom labels have the exact bank intersection;
incompatible labels have no common target row. -/
theorem capped_actual_atom_bank_pair (D E : Finset (ℕ × ℕ)) (s M h U : ℕ)
    (hp : 0 < h) (smooth : ∀ p : ℕ, p.Prime → p ∣ h → p ≤ U)
    (pr : ∀ a ∈ D ∪ E, a.1.Prime ∧ U < a.1 ∧ 0 < a.2)
    (di : Set.InjOn Prod.fst (↑D : Set (ℕ × ℕ)))
    (ei : Set.InjOn Prod.fst (↑E : Set (ℕ × ℕ))) :
    cappedActualExactBank s M (h*D.prod cappedActualAtomValue) U ∩
      cappedActualExactBank s M (h*E.prod cappedActualAtomValue) U =
        if Set.InjOn Prod.fst (↑(D ∪ E) : Set (ℕ × ℕ)) then
          cappedActualExactBank s M (h*(D ∪ E).prod cappedActualAtomValue) U else ∅ := by
  classical
  let v := cappedActualAtomValue
  let d := D.prod v
  let e := E.prod v
  have dpr (a : ℕ × ℕ) (ad : a ∈ D) := (pr a (mem_union_left _ ad)).1
  have epr (a : ℕ × ℕ) (ae : a ∈ E) := (pr a (mem_union_right _ ae)).1
  have dp : 0 < d := prod_pos (fun a ha => pow_pos (dpr a ha).pos _)
  have ep : 0 < e := prod_pos (fun a ha => pow_pos (epr a ha).pos _)
  have dm (p : ℕ) : (h*d).factorization p = h.factorization p+d.factorization p := by
    rw [Nat.factorization_mul hp.ne' dp.ne',Finsupp.add_apply]
  have em (p : ℕ) : (h*e).factorization p = h.factorization p+e.factorization p := by
    rw [Nat.factorization_mul hp.ne' ep.ne',Finsupp.add_apply]
  have external (a : ℕ × ℕ) (au : a ∈ D ∪ E) : h.factorization a.1 = 0 := by
    have q := pr a au
    apply Nat.factorization_eq_zero_of_not_dvd
    intro ah
    exact (not_le_of_gt q.2.1) (smooth _ q.1 ah)
  have du (a : ℕ × ℕ) (ad : a ∈ D) : (h*d).factorization a.1 = a.2 := by
    rw [dm,external a (mem_union_left _ ad),zero_add]
    exact capped_actual_atom_product_valuation D a dpr di ad
  have eu (a : ℕ × ℕ) (ae : a ∈ E) : (h*e).factorization a.1 = a.2 := by
    rw [em,external a (mem_union_right _ ae),zero_add]
    exact capped_actual_atom_product_valuation E a epr ei ae
  have dr (p : ℕ) (pd : p ∈ primesTo U) : d.factorization p = 0 :=
    capped_actual_atom_product_valuation_absent D p dpr (fun a ad eq => by
      have le := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp pd).1)
      have gt := (pr a (mem_union_left _ ad)).2.1
      omega)
  have er (p : ℕ) (pe : p ∈ primesTo U) : e.factorization p = 0 :=
    capped_actual_atom_product_valuation_absent E p epr (fun a ae eq => by
      have le := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp pe).1)
      have gt := (pr a (mem_union_right _ ae)).2.1
      omega)
  have hit {p : ℕ} (pp : p.Prime) {A : Finset (ℕ × ℕ)} (prA : ∀ a ∈ A, a.1.Prime)
      (div : p ∣ A.prod v) : ∃ a ∈ A, a.1 = p := by
    by_contra hn
    have z := capped_actual_atom_product_valuation_absent A p prA (fun a ha he => hn ⟨a,ha,he⟩)
    have pos := pp.factorization_pos_of_dvd
      (prod_pos (fun a ha => pow_pos (prA a ha).pos _) : 0 < A.prod v).ne' div
    exact pos.ne' z
  by_cases compat : Set.InjOn Prod.fst (↑(D ∪ E) : Set (ℕ × ℕ))
  · rw [if_pos compat]
    have sameSmall (p : ℕ) (pp : p ∈ primesTo U) :
        (h*d).factorization p = (h*e).factorization p := by rw [dm,em,dr p pp,er p pp]
    have sameCommon (p : ℕ) (pp : p.Prime) (pd : p ∣ h*d) (pe : p ∣ h*e) :
        (h*d).factorization p = (h*e).factorization p := by
      by_cases ph : p ∣ h
      · have pm : p ∈ primesTo U :=
          mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (smooth p pp ph)),pp⟩
        exact sameSmall p pm
      · obtain ⟨a,ad,ap⟩ := hit pp dpr ((pp.dvd_mul.mp pd).resolve_left ph)
        obtain ⟨b,be,bp⟩ := hit pp epr ((pp.dvd_mul.mp pe).resolve_left ph)
        have eq := compat (mem_union_left _ ad) (mem_union_right _ be) (ap.trans bp.symm)
        rw [← ap,du a ad,ap,← bp,eu b be,eq]
    rw [capped_actual_exact_bank_intersection s M (h*d) (h*e) U
      (Nat.mul_pos hp dp) (Nat.mul_pos hp ep) sameSmall sameCommon,
      Nat.lcm_mul_left, capped_actual_lcm_atom_products D E (fun a ha => (pr a ha).1) compat]
  · rw [if_neg compat]
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨xd,xe⟩ := mem_inter.mp hx
    apply compat
    have cross (a b : ℕ × ℕ) (ad : a ∈ D) (be : b ∈ E) (ab : a.1 = b.1) : a = b := by
      have da : a.1 ∣ h*d := dvd_mul_of_dvd_right
        ((dvd_pow_self _ (pr a (mem_union_left _ ad)).2.2.ne').trans (dvd_prod_of_mem v ad)) h
      have eb : b.1 ∣ h*e := dvd_mul_of_dvd_right
        ((dvd_pow_self _ (pr b (mem_union_right _ be)).2.2.ne').trans (dvd_prod_of_mem v be)) h
      have xd' := capped_actual_exact_bank_valuation s M (h*d) U x a.1
        (Nat.mul_pos hp dp) (dpr a ad) da xd
      have xe' := capped_actual_exact_bank_valuation s M (h*e) U x b.1
        (Nat.mul_pos hp ep) (epr b be) eb xe
      rw [du a ad,ab] at xd'
      rw [eu b be] at xe'
      exact Prod.ext ab (xd'.symm.trans xe')
    intro a au b bu eq
    rcases mem_union.mp au with ad | ae <;> rcases mem_union.mp bu with bd | be
    · exact di ad bd eq
    · exact cross a b ad be eq
    · exact (cross b a bd ae eq.symm).symm
    · exact ei ae be eq

/-- §6 common-root family transfer: exact-atom intersections supply the
second moment whenever each label has the stated single-bank lower bound. -/
theorem capped_actual_common_root_union (P : Finset (ℕ × ℕ))
    (F : Finset (Finset (ℕ × ℕ))) (q : ℕ × ℕ) (s M h U N R : ℕ) (c : ℝ)
    (hp : 0 < h) (hu : 2 ≤ U) (capacity : h*U*N ≤ M) (cn : 0 ≤ c)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ h → p ≤ U)
    (pr : ∀ a ∈ P, a.1.Prime ∧ U < a.1 ∧ 0 < a.2) (qp : q ∈ P)
    (fam : ∀ D ∈ F, D ⊆ P ∧ D.card ≤ R ∧ q ∈ D ∧
      (D.prod cappedActualAtomValue)^2 ≤ N*cappedActualAtomValue q ∧
      Set.InjOn Prod.fst (↑D : Set (ℕ × ℕ))) :
    let V := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
    let H := (M:ℝ)/h*V
    let C := 72*Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
    let banks := fun D : Finset (ℕ × ℕ) => cappedActualExactBank s M
      (h*D.prod cappedActualAtomValue) U
    let S := H*∑ D ∈ F, (1:ℝ)/(D.prod cappedActualAtomValue : ℕ)
    (∀ D ∈ F, c*(H/(D.prod cappedActualAtomValue:ℕ)) ≤ ((banks D).card:ℝ)) →
      (c*S)^2 ≤ ((F.biUnion banks).card:ℝ)*
        (C*(2:ℝ)^R*Real.exp (∑ p ∈ P, (1:ℝ)/cappedActualAtomValue p)*S) := by
  classical
  intro V H C banks S lower
  let v := cappedActualAtomValue
  let μ := ∑ p ∈ P, (1:ℝ)/v p
  have Vn : 0 ≤ V := by
    apply prod_nonneg
    intro p pp
    have pr := (mem_filter.mp pp).2
    exact sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast pr.one_lt.le) (by positivity))
  have Hn : 0 ≤ H := by unfold H; positivity
  have Cn : 0 ≤ C := by unfold C; positivity
  have pos (D : Finset (ℕ × ℕ)) (sub : D ⊆ P) : 0 < D.prod v :=
    prod_pos (fun a ha => pow_pos (pr a (sub ha)).1.pos _)
  have pair (D E : Finset (ℕ × ℕ)) (hd : D ∈ F) (he : E ∈ F)
      (compat : Set.InjOn Prod.fst (↑(D ∪ E) : Set (ℕ × ℕ))) :
      ((banks D ∩ banks E).card:ℝ) ≤ C*H/((D.prod v).lcm (E.prod v):ℕ) := by
    have facts := fun a ha => pr a (union_subset (fam D hd).1 (fam E he).1 ha)
    have positive := pos (D ∪ E) (union_subset (fam D hd).1 (fam E he).1)
    have vlcm := capped_actual_lcm_atom_products D E (fun a ha => (facts a ha).1) compat
    have qp' : 0 < v q := pow_pos (pr q qp).1.pos _
    have bound := full_atom_common_root_lcm (D.prod v) (E.prod v) (v q) N qp'
      (dvd_prod_of_mem v (fam D hd).2.2.1) (dvd_prod_of_mem v (fam E he).2.2.1)
      (fam D hd).2.2.2.1 (fam E he).2.2.2.1
    change (D.prod v).lcm (E.prod v) = (D ∪ E).prod v at vlcm
    have bl : (D ∪ E).prod v ≤ N := by simpa only [vlcm] using bound
    have len : (U:ℝ) ≤ (M:ℝ)/(h*(D ∪ E).prod v:ℕ) := by
      apply (le_div_iff₀ (by exact_mod_cast Nat.mul_pos hp positive :
        (0:ℝ)<(h*(D ∪ E).prod v:ℕ))).mpr
      exact_mod_cast (show U*(h*(D ∪ E).prod v) ≤ M by
        simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
          (Nat.mul_le_mul_left (h*U) bl).trans capacity)
    have estimate := capped_actual_exact_bank_selberg_upper s M (h*(D∪E).prod v) U
      (Nat.mul_pos hp positive) hu len
    change ((cappedActualExactBank s M (h*D.prod v) U ∩
      cappedActualExactBank s M (h*E.prod v) U).card:ℝ) ≤ _
    rw [capped_actual_atom_bank_pair D E s M h U hp smooth facts
      (fam D hd).2.2.2.2 (fam E he).2.2.2.2, if_pos compat]
    refine estimate.trans_eq ?_
    dsimp [C,H,V]
    rw [vlcm]
    push_cast
    ring
  have byrow (D : Finset (ℕ × ℕ)) (hd : D ∈ F) :
      (∑ E ∈ F, ((banks D ∩ banks E).card:ℝ)) ≤
        C*(2:ℝ)^R*Real.exp μ*(H/(D.prod v:ℕ)) := by
    let G := F.filter fun E => Set.InjOn Prod.fst (↑(D ∪ E) : Set (ℕ × ℕ))
    have equal : (∑ E ∈ F, ((banks D ∩ banks E).card:ℝ)) =
        ∑ E ∈ G, ((banks D ∩ banks E).card:ℝ) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro E he heG
      have neg : ¬Set.InjOn Prod.fst (↑(D ∪ E) : Set (ℕ × ℕ)) :=
        fun h => heG (mem_filter.mpr ⟨he,h⟩)
      change ((cappedActualExactBank s M (h*D.prod v) U ∩
        cappedActualExactBank s M (h*E.prod v) U).card:ℝ) = 0
      rw [capped_actual_atom_bank_pair D E s M h U hp smooth
        (fun a ha => pr a (union_subset (fam D hd).1 (fam E he).1 ha))
        (fam D hd).2.2.2.2 (fam E he).2.2.2.2, if_neg neg]
      simp
    rw [equal]
    have first := sum_le_sum (fun E he => pair D E hd (mem_filter.mp he).1 (mem_filter.mp he).2)
    have second := capped_actual_compatible_atom_lcm_sum P D G (fun a ha => (pr a ha).1)
      (fam D hd).1 (fun E he => (fam E (mem_filter.mp he).1).1)
      (fun E he => (mem_filter.mp he).2)
    calc
      _ ≤ C*H*∑ E ∈ G, 1/(((D.prod v).lcm (E.prod v):ℕ):ℝ) := by
        simpa only [mul_sum,div_eq_mul_inv,one_mul] using first
      _ ≤ C*H*((2:ℝ)^D.card*Real.exp μ/(D.prod v:ℕ)) :=
        mul_le_mul_of_nonneg_left second (mul_nonneg Cn Hn)
      _ ≤ _ := by
        rw [show C*H*((2:ℝ)^D.card*Real.exp μ/(D.prod v:ℕ)) =
          C*(2:ℝ)^D.card*Real.exp μ*(H/(D.prod v:ℕ)) by ring]
        gcongr <;> first | exact (fam D hd).2.1 | norm_num
  have upper : (∑ D ∈ F, ∑ E ∈ F, ((banks D ∩ banks E).card:ℝ)) ≤
      C*(2:ℝ)^R*Real.exp μ*S := by
    refine (sum_le_sum byrow).trans_eq ?_
    dsimp [S,v]
    simp only [div_eq_mul_inv,one_mul,mul_assoc,← mul_sum]
  have low : c*S ≤ ∑ D ∈ F, ((banks D).card:ℝ) := by
    dsimp [S]
    simp only [mul_sum,div_eq_mul_inv,one_mul]
    exact sum_le_sum lower
  have nS : 0 ≤ S := mul_nonneg Hn (sum_nonneg (fun _ _ => by positivity))
  calc
    _ ≤ (∑ D ∈ F, ((banks D).card:ℝ))^2 :=
      pow_le_pow_left₀ (mul_nonneg cn nS) low _
    _ ≤ _ := (family_union_second_moment F banks).trans
      (mul_le_mul_of_nonneg_left upper (by positivity))

end Erdos708
