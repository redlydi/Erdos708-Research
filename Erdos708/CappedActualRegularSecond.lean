import Erdos708.AnalyticFiniteInputs

namespace Erdos708
open Finset

/-- §5 (12): direct comparison to the actual shifted capped hinge. -/
theorem capped_regular_second_maximum_of_hinge
    (s M p r k : ℕ) (G E : Finset ℕ) (z : ℕ → ℝ)
    (κ lam P₀ σ : ℝ) (L : List ℕ)
    (kp : 0 < κ) (lp : 0 < lam) (pp : 0 < P₀) (sp : 0 < σ)
    (unit : lam/2 ≤ 1) (large : 4 ≤ r)
    (ep : E ⊆ primesTo M) (sig : ∀ a ∈ E, κ < z a)
    (price : ∀ a ∈ primesTo M, 0 ≤ z a ∧ z a ≤ 1)
    (rare : reciprocalMass E ≤ 1/8)
    (root : p ∈ G) (rows : ∀ a ∈ L, a ∈ G ∧ a ≤ r)
    (pool : ∀ a ∈ G, ∀ D : Finset ℕ, ∃ Q ⊆ E \ D,
      lam - (D.card:ℝ)*(1/P₀) ≤ reciprocalMass Q ∧
      reciprocalMass Q ≤ lam+1/P₀ ∧ ∀ q ∈ Q, P₀ < (q:ℝ) ∧ q < a ∧ |z q-z a| ≤ κ^2)
    (fit : p*L.prod*r ≤ M) (len : L.length ≤ k)
    (lossK : (k:ℝ)*(1/P₀) ≤ lam/2)
    (roundK : ((k:ℝ)+1)*κ^2 ≤ σ/2)
    (gapK : (k.factorial:ℝ) * ((σ+2) *
      ∑ b ∈ window s M, max (cappedLoad (primesTo M)
        (fun p j => min (z p*(j:ℝ)) 1) b-1) 0) <
      σ*κ*((M:ℝ)/2)*(lam/2)^(k+1)) :
    z p+(L.map z).sum ≤ 1+σ := by
  classical
  by_contra! over
  have lc : (L.length:ℝ) ≤ k := by exact_mod_cast len
  have loss := (mul_le_mul_of_nonneg_right lc (one_div_pos.mpr pp).le).trans lossK
  have rounding : ((L.length:ℝ)+1)*κ^2 ≤ σ/2 :=
    (mul_le_mul_of_nonneg_right (add_le_add lc le_rfl) (sq_nonneg κ)).trans roundK
  obtain ⟨Q,qe,F,data,mass⟩ := slow_second_maximum_replacements G E z κ lam P₀ σ
    M p r L lp pp root rows pool loss fit rounding over
  have pr : ∀ a ∈ primesTo M, a.Prime := fun _ h => (mem_filter.mp h).2
  let C := fun (q : ℕ) (D : Finset ℕ) => (window s M).filter fun b =>
    q*D.prod id ∣ b ∧ ((E.erase q).filter fun a => a < r ∧ a ∣ b) = D
  let B := fun q => (F q).biUnion (C q)
  have lower (q : ℕ) (hq : q ∈ Q) :
      (M:ℝ)/2 * (∑ D ∈ F q, 1/((q:ℝ)*((D.prod id:ℕ):ℝ))) ≤ (B q).card := by
    obtain ⟨dis,cnt⟩ := slow_second_maximum_banks s M q r E (F q)
      (fun a ha => pr a (ep ha)) (qe hq) large rare (by
        intro D hd
        obtain ⟨de,_,lim,ok,_⟩ := (data q hq).2.2 D hd
        exact ⟨de,fun b hb => (lim b hb).2,ok⟩)
    unfold B
    rw [card_biUnion dis,Nat.cast_sum,mul_sum]
    exact sum_le_sum cnt
  let Z := cappedLoad (primesTo M) (fun p j => min (z p * (j:ℝ)) 1)
  have loadBound (b : ℕ) (hb : b ∈ window s M) (T : Finset ℕ)
      (te : T ⊆ E) (dv : ∀ a ∈ T, a ∣ b) : T.sum z ≤ Z b := by
    have bp : 0 < b := lt_of_le_of_lt (Nat.zero_le s) (mem_Ioc.mp hb).1
    calc
      _ ≤ ∑ a ∈ T, min (z a * (b.factorization a:ℝ)) 1 := by
        apply sum_le_sum
        intro a ha
        have h := ep (te ha)
        have v : 1 ≤ b.factorization a :=
          ((pr a h).pow_dvd_iff_le_factorization bp.ne').mp (by simpa using dv a ha)
        exact le_min (le_mul_of_one_le_right (price a h).1 (by exact_mod_cast v)) (price a h).2
      _ ≤ Z b := by
        unfold Z cappedLoad
        apply sum_le_sum_of_subset_of_nonneg (te.trans ep)
        exact fun a h _ => le_min (mul_nonneg (price a h).1 (Nat.cast_nonneg _)) zero_le_one
  have point (b : ℕ) (hb : b ∈ window s M) :
      σ*κ*(∑ q ∈ Q, if b ∈ B q then (1:ℝ) else 0) ≤ (σ+2)*max (Z b-1) 0 := by
    let T := Q.filter (fun q => b ∈ B q)
    have te : T ⊆ E := (filter_subset _ _).trans qe
    have dv : ∀ q ∈ T, q ∣ b := by
      intro q hq
      obtain ⟨D,_,h⟩ := mem_biUnion.mp (mem_filter.mp hq).2
      exact (dvd_mul_right q (D.prod id)).trans (mem_filter.mp h).2.1
    rw [sum_boole]
    change σ*κ*(T.card:ℝ) ≤ _
    by_cases empty : T = ∅
    · rw [empty,card_empty,Nat.cast_zero,mul_zero]
      exact mul_nonneg (by positivity) (le_max_right _ _)
    obtain ⟨q,hq⟩ := nonempty_iff_ne_empty.mpr empty
    obtain ⟨qq,hbq⟩ := mem_filter.mp hq
    obtain ⟨D,hd,h⟩ := mem_biUnion.mp hbq
    obtain ⟨de,_,_,_,sat⟩ := (data q qq).2.2 D hd
    have no : q ∉ D := fun h => (mem_sdiff.mp (de h)).2 (mem_singleton_self _)
    have pay := loadBound b hb (insert q D)
      (insert_subset (qe qq) (fun _ h => (mem_sdiff.mp (de h)).1)) (by
        intro a ha
        rcases mem_insert.mp ha with e|ad
        · subst a; exact dv q hq
        have dd : a ∣ D.prod id := Finset.dvd_prod_of_mem id ad
        exact dd.trans ((dvd_mul_left _ q).trans (mem_filter.mp h).2.1))
    rw [sum_insert no] at pay
    have roots : κ*T.card ≤ Z b := by
      apply le_trans _ (loadBound b hb T te dv)
      calc
        _ = ∑ _a ∈ T, κ := by rw [sum_const,nsmul_eq_mul,mul_comm]
        _ ≤ _ := sum_le_sum fun a ha => (sig a (te ha)).le
    have eq : max (Z b-1) 0 = Z b-1 := max_eq_left (by linarith)
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_left roots sp.le,pay,sat]
  have sub (q : ℕ) : B q ⊆ window s M := by
    intro b hb
    obtain ⟨D,_,h⟩ := mem_biUnion.mp hb
    exact (mem_filter.mp h).1
  have paid := sum_le_sum point
  rw [← mul_sum,← mul_sum,sum_comm] at paid
  have eq (q : ℕ) : (∑ b ∈ window s M, if b ∈ B q then (1:ℝ) else 0) = (B q).card := by
    rw [sum_boole,show (window s M).filter (fun b => b ∈ B q) = B q by
      ext b
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨sub q h,h⟩⟩]
  simp_rw [eq] at paid
  let H := ∑ b ∈ window s M, max (Z b-1) 0
  have nn : 0 ≤ H := sum_nonneg fun b _ => le_max_right _ _
  have boxes := sum_le_sum lower
  rw [← mul_sum] at boxes
  have bound := (mul_le_mul_of_nonneg_left boxes (mul_pos sp kp).le).trans paid
  change _ ≤ (σ+2)*H at bound
  have fn : (L.length.factorial:ℝ) ≤ k.factorial := by
    exact_mod_cast Nat.factorial_le len
  have pn : (lam/2)^(k+1) ≤ (lam/2)^(L.length+1) :=
    pow_le_pow_of_le_one (by positivity) unit (Nat.succ_le_succ len)
  change (k.factorial:ℝ)*((σ+2)*H) < _ at gapK
  have gap := lt_of_le_of_lt (mul_le_mul_of_nonneg_right fn
    (mul_nonneg (by positivity : 0 ≤ σ+2) nn)) (gapK.trans_le
      (mul_le_mul_of_nonneg_left pn (by positivity)))
  refine (not_lt_of_ge ?_) gap
  calc
    _ ≤ σ*κ*((M:ℝ)/2)*((L.length.factorial:ℝ) *
          ∑ q ∈ Q, ∑ D ∈ F q, 1/((q:ℝ)*((D.prod id:ℕ):ℝ))) :=
      mul_le_mul_of_nonneg_left mass (by positivity)
    _ = (L.length.factorial:ℝ)*(σ*κ*((M:ℝ)/2 *
          ∑ q ∈ Q, ∑ D ∈ F q, 1/((q:ℝ)*((D.prod id:ℕ):ℝ)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)

/-- A violating list can be shortened to the prescribed test rank. -/
theorem capped_regular_second_maximum_trim (M p r k : ℕ) (G : Finset ℕ)
    (z : ℕ → ℝ) (κ σ : ℝ) (J : List ℕ)
    (sn : σ ≤ 1) (kp : 0 < κ) (high : 2 ≤ (k:ℝ)*κ)
    (sig : ∀ a ∈ G, κ < z a) (pos : ∀ a ∈ G, 0 < a)
    (root : p ∈ G) (src : ∀ a ∈ J, a ∈ G ∧ a ≤ r)
    (fit : p*J.prod*r ≤ M)
    (over : 1+σ < z p + (J.map z).sum) :
    ∃ L : List ℕ, (∀ a ∈ L, a ∈ G ∧ a ≤ r) ∧ p*L.prod*r ≤ M ∧
      1+σ < z p+(L.map z).sum ∧ L.length ≤ k := by
  have many (T : List ℕ) (ok : ∀ a ∈ T, a ∈ G ∧ a ≤ r) :
      (T.length:ℝ)*κ ≤ (T.map z).sum := by
    induction T with
    | nil => simp
    | cons a t ih =>
      rw [List.length_cons,List.map_cons,List.sum_cons]
      push_cast
      linarith only [sig a (ok a (by simp)).1,ih (fun b hb => ok b (by simp [hb]))]
  induction J with
  | nil => exact ⟨[],src,fit,over,Nat.zero_le _⟩
  | cons a t ih =>
    by_cases short : (a::t).length ≤ k
    · exact ⟨a::t,src,fit,over,short⟩
    have tk : k ≤ t.length := by simp only [List.length_cons] at short; omega
    have ok : ∀ b ∈ t, b ∈ G ∧ b ≤ r := fun b hb => src b (by simp [hb])
    have fits : p*t.prod*r ≤ M := by
      rw [List.prod_cons] at fit
      have h : t.prod ≤ a*t.prod := by
        simpa using Nat.mul_le_mul_right t.prod (show 1 ≤ a from pos a (src a (by simp)).1)
      exact (Nat.mul_le_mul_right r (Nat.mul_le_mul_left p h)).trans fit
    have big : 1+σ < z p + (t.map z).sum := by
      linarith only [sn,high,many t ok,sig p root,kp,
        mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ t.length by exact_mod_cast tk) kp.le]
    exact ih ok fits big

theorem capped_regular_second_maximum_arbitrary_list
    (s M p r k : ℕ) (G E : Finset ℕ) (z : ℕ → ℝ)
    (κ lam P₀ σ : ℝ) (L : List ℕ)
    (kp : 0 < κ) (lp : 0 < lam) (pp : 0 < P₀) (sp : 0 < σ)
    (unit : lam/2 ≤ 1) (large : 4 ≤ r)
    (ep : E ⊆ primesTo M) (sig : ∀ a ∈ E, κ < z a)
    (price : ∀ a ∈ primesTo M, 0 ≤ z a ∧ z a ≤ 1)
    (rare : reciprocalMass E ≤ 1/8)
    (root : p ∈ G) (rows : ∀ a ∈ L, a ∈ G ∧ a ≤ r)
    (pool : ∀ a ∈ G, ∀ D : Finset ℕ, ∃ Q ⊆ E \ D,
      lam - (D.card:ℝ)*(1/P₀) ≤ reciprocalMass Q ∧
      reciprocalMass Q ≤ lam+1/P₀ ∧ ∀ q ∈ Q, P₀ < (q:ℝ) ∧ q < a ∧ |z q-z a| ≤ κ^2)
    (fit : p*L.prod*r ≤ M) (su : σ ≤ 1) (high : 2 ≤ (k:ℝ)*κ)
    (Gsig : ∀ a ∈ G, κ < z a) (Gpos : ∀ a ∈ G, 0 < a)
    (lossK : (k:ℝ)*(1/P₀) ≤ lam/2)
    (roundK : ((k:ℝ)+1)*κ^2 ≤ σ/2)
    (gapK : (k.factorial:ℝ) * ((σ+2) *
      ∑ b ∈ window s M, max (cappedLoad (primesTo M)
        (fun p j => min (z p*(j:ℝ)) 1) b-1) 0) <
      σ*κ*((M:ℝ)/2)*(lam/2)^(k+1)) :
    z p+(L.map z).sum ≤ 1+σ := by
  classical
  by_contra! h
  obtain ⟨Ls,hrows,hfit,hover,hlen⟩ :=
    capped_regular_second_maximum_trim M p r k G z κ σ L su kp high Gsig Gpos root rows fit h
  exact (not_lt_of_ge
    (capped_regular_second_maximum_of_hinge s M p r k G E z κ lam P₀ σ Ls
      kp lp pp sp unit large ep sig price rare root hrows pool hfit hlen lossK roundK gapK)) hover

end Erdos708



