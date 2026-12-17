import Erdos708.SlowOrderedBanks

namespace Erdos708
open Finset Filter
noncomputable section

/-!
Source: `reports/03-transfer/erdos708-slow-density-and-fixed-gap.md`,
§3 (retained squarefree rows), §5 (the already obtained budgets), and §6,
last two paragraphs and (9).  The full-price exception below uses the
actual ordered-bank penalty, not an additional payment resource.

This file is a candidate proof.  No kernel compilation or foundational audit was
run while preparing it; it must not be used to promote source coverage.
-/

/-- The unique full small-prime profile in §3. -/
def slowActualProfile (U a : ℕ) : ℕ :=
  if ap : 0 < a then (slow_exact_profile_partition U a ap).choose else 1

theorem slowActualProfile_spec (U a : ℕ) (ap : 0 < a) :
    0 < slowActualProfile U a ∧ slowActualProfile U a ∣ a ∧
      (∀ p : ℕ, p.Prime → p ∣ slowActualProfile U a → p ∈ primesTo U) ∧
      (∀ p ∈ primesTo U, ¬p ∣ a/slowActualProfile U a) := by
  simpa only [slowActualProfile, dif_pos ap] using
    (slow_exact_profile_partition U a ap).choose_spec.1

/-- The actual full-base capped load, including all prime valuations. -/
def slowActualLoad (M : ℕ) (z : ℕ → ℝ) : ℕ → ℝ :=
  cappedLoad (primesTo M) (fun p j => min (z p * (j:ℝ)) 1)

private theorem slow_actual_prime_split (M U : ℕ) (um : U ≤ M) :
    primesTo U ∪ (primesTo M).filter (fun p => U < p) = primesTo M := by
  ext p
  constructor
  · intro hp
    rcases mem_union.mp hp with pu|pq
    · obtain ⟨pr,pp⟩ := mem_filter.mp pu
      exact mem_filter.mpr ⟨mem_range.mpr (by have h := mem_range.mp pr; omega),pp⟩
    · exact (mem_filter.mp pq).1
  · intro pm
    by_cases pu : p ≤ U
    · exact mem_union_left _ (mem_filter.mpr
        ⟨mem_range.mpr (by omega),(mem_filter.mp pm).2⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨pm,by omega⟩)

private theorem slow_actual_prime_disjoint (M U : ℕ) :
    Disjoint (primesTo U) ((primesTo M).filter (fun p => U < p)) := by
  apply disjoint_left.mpr
  intro p pu pq
  have pl := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp pu).1)
  exact (not_lt_of_ge pl) (mem_filter.mp pq).2

private theorem slow_actual_external_dvd (M U a p : ℕ) (ap : 0 < a)
    (pq : p ∈ (primesTo M).filter (fun p => U < p)) :
    p ∣ a ↔ p ∣ a/slowActualProfile U a := by
  have prof := slowActualProfile_spec U a ap
  have pp := (mem_filter.mp (mem_filter.mp pq).1).2
  have ph : ¬p ∣ slowActualProfile U a := by
    intro pd
    have pu := prof.2.2.1 p pp pd
    have le := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp pu).1)
    exact (not_lt_of_ge le) (mem_filter.mp pq).2
  constructor
  · intro pd
    have d : p ∣ (a/slowActualProfile U a)*slowActualProfile U a := by
      rwa [Nat.div_mul_cancel prof.2.1]
    exact (pp.dvd_mul.mp d).resolve_right ph
  · intro pd
    exact pd.trans ⟨slowActualProfile U a, (Nat.div_mul_cancel prof.2.1).symm⟩

/-- §3: the source identity and target inequality for the actual cap.
There is no squarefree or rank restriction on the target inequality. -/
theorem slow_actual_profile_load (M U a : ℕ) (P : Finset ℕ) (z : ℕ → ℝ)
    (um : U ≤ M) (ap : 0 < a)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1)
    (sub : P ⊆ (primesTo M).filter (fun p => U < p)) :
    let h := slowActualProfile U a
    let Q := (primesTo M).filter (fun p => U < p)
    slowActualLoad U z h + (P.filter (· ∣ a)).sum z ≤ slowActualLoad M z a ∧
    ((∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a) →
      slowActualLoad M z a = slowActualLoad U z h +
        (Q.filter (· ∣ a/h)).sum z) := by
  classical
  intro h Q
  have prof := slowActualProfile_spec U a ap
  have split : primesTo U ∪ Q = primesTo M := slow_actual_prime_split M U um
  have data :
      slowActualLoad U z h + (∑ p ∈ Q, if p ∣ a then z p else 0) ≤
        slowActualLoad M z a ∧
      ((∀ p ∈ Q, ¬p^2 ∣ a) → slowActualLoad M z a =
        slowActualLoad U z h + (∑ p ∈ Q, if p ∣ a then z p else 0)) := by
    simpa only [slowActualLoad, cappedLoad, split] using
      (slow_profile_capped_load a h (primesTo U) Q z ap prof.2.1
        (by intro p hp; rw [split] at hp; exact (mem_filter.mp hp).2)
        (slow_actual_prime_disjoint M U) prof.2.2.2
        (fun p hp => price p (mem_filter.mp hp).1))
  have eq : Q.filter (· ∣ a) = Q.filter (· ∣ a/h) := by
    ext p
    simp only [mem_filter]
    exact and_congr_right fun hp => slow_actual_external_dvd M U a p ap hp
  constructor
  · have inc : P.filter (· ∣ a) ⊆ Q.filter (· ∣ a) := by
      intro p hp
      exact mem_filter.mpr ⟨sub (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
    have le : (P.filter (· ∣ a)).sum z ≤ (Q.filter (· ∣ a)).sum z :=
      sum_le_sum_of_subset_of_nonneg inc
        (fun p hp _ => (price p (mem_filter.mp (mem_filter.mp hp).1).1).1)
    exact (add_le_add_left le _).trans (by simpa only [sum_filter] using data.1)
  · intro sf
    have val := data.2 (fun p hp => sf p (mem_filter.mp hp).1 (mem_filter.mp hp).2)
    simpa only [slowActualLoad, cappedLoad, split, ← sum_filter, eq] using val

set_option maxHeartbeats 300000 in
/-- §6: finite count-to-full-price application, with the exception defined
by actual total external rank.  The source overload, squarefreeness and
profile bounds are the retained-source conditions of §§3,5. -/
theorem slow_actual_low_rank_full_price_reserve :
    ∃ C : ℝ, 0 < C ∧ ∀ (s M R : ℕ) (x δ K n : ℝ)
      (T : Finset ℕ) (z : ℕ → ℝ),
      let Ureal := Real.exp (Real.log (M:ℝ)/(Real.exp x)^3)
      let U := ⌊Ureal⌋₊
      let profile := slowActualProfile U
      let core := slowActualLoad U z
      let Q := (primesTo M).filter (fun p => U < p)
      let P := Q.filter (fun q => 1/x^2 < z q)
      let r := R+4200
      1 < M → U ≤ M → 2 ≤ U → 20 ≤ Real.log (U:ℝ) → 31 ≤ x →
      0 < R → 3 ≤ Real.log (M:ℝ)/(26*(R:ℝ)) →
      2 ≤ Real.log (M:ℝ)/(12*(r:ℝ)) → 0 < δ →
      (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) →
      T ⊆ window 0 M →
      (∀ a ∈ T, (profile a)^2 ≤ M ∧ core (profile a) < 1 ∧
        (∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a) ∧
        (P.filter (· ∣ a/profile a)).card ≤ R ∧
        2+δ/2 < core (profile a)+(P.filter (· ∣ a/profile a)).sum z) →
      (∑ b ∈ (window s M).filter (fun b => core (profile b) < 1),
        max (slowActualLoad M z b-1) 0) ≤ K*n*x →
      let L := Real.log (M:ℝ)
      let Z := ⌊Real.exp (L/(12*(r:ℝ)))⌋₊
      let V := ∏ q ∈ primesTo U, (1-1/(q:ℝ))
      let B := 14/(L/(26*(R:ℝ)))*Real.exp (reciprocalMass P)
      let J := C*(2:ℝ)^R*Real.exp (reciprocalMass P)+288*B*(1+1/Real.log 2)/V
      let η := (Real.exp (-L/12)+(1+reciprocalMass Q)^r*Real.log 4/Real.log Z*Real.exp 1)/V
      let E := T.filter (fun a => (Q.filter (· ∣ a/profile a)).card ≤ r)
      (∑ a ∈ E, slowActualLoad M z a) ≤
        (1+(r:ℝ))*(4*(1+δ/4)/(δ/4))*x^2*(J*η)*(K*n*x) ∧
      ∀ a ∈ T \ E,
        let W := Q.filter (· ∣ a/profile a)
        let S := P.filter (· ∣ a/profile a)
        U^4200 ≤ (W \ S).prod id ∧
        Ureal^4200 ≤ (((W \ S).prod id:ℕ):ℝ) ∧
        (W \ S).prod id*S.prod id = a/profile a ∧
        ((S.prod id:ℕ):ℝ) ≤ (M:ℝ)/profile a/Ureal^4200 := by
  classical
  obtain ⟨C,cp,count⟩ := slow_actual_low_rank_source_count
  refine ⟨C,cp,?_⟩
  intro s M R x δ K n T z Ureal U profile core Q P r mp um hu ul x31 rp room roomr dp
    price src retained budget L Z V B J η E
  have xp : 0 < x := by linarith only [x31]
  have rr : 0 < r := by dsimp [r]; omega
  have qr (q : ℕ) (hq : q ∈ Q) : q.Prime :=
    (mem_filter.mp (mem_filter.mp hq).1).2
  have pq : P ⊆ Q := filter_subset _ _
  have zn (q : ℕ) (hq : q ∈ primesTo M) : 0 ≤ z q := (price q hq).1
  have coreN (h : ℕ) : 0 ≤ core h := by
    change 0 ≤ ∑ q ∈ primesTo U, min (z q*(h.factorization q:ℝ)) 1
    apply sum_nonneg
    intro q hq
    have qm : q ∈ primesTo M := by
      rw [← slow_actual_prime_split M U um]
      exact mem_union_left _ hq
    exact le_min (mul_nonneg (zn q qm) (Nat.cast_nonneg _)) zero_le_one
  let z₀ := fun q => if q ∈ primesTo M then z q else 0
  have zEq (q : ℕ) (hq : q ∈ Q) : z₀ q=z q := by
    exact if_pos (mem_filter.mp hq).1
  have zNonneg (q : ℕ) : 0 ≤ z₀ q := by
    dsimp [z₀]
    split_ifs with h
    · exact zn q h
    · exact le_rfl
  have sumEq (D : Finset ℕ) (ds : D ⊆ Q) : D.sum z₀=D.sum z :=
    sum_congr rfl (fun q hq => zEq q (ds hq))
  have pos (a : ℕ) (ha : a ∈ T) : 0 < a := (mem_Ioc.mp (src ha)).1
  have whole (a : ℕ) (ha : a ∈ T) :
      (Q.filter (· ∣ a/profile a)).prod id = a/profile a := by
    have prof := slowActualProfile_spec U a (pos a ha)
    exact slow_retained_external_factorization M U a (profile a) (src ha)
      prof.1 prof.2.1 prof.2.2.2 (retained a ha).2.2.1
  have prof (a : ℕ) (ap : 0 < a) := slowActualProfile_spec U a ap
  have eSub : E ⊆ T := filter_subset _ _
  have bad (a : ℕ) (ha : a ∈ E) :
      (profile a)^2 ≤ M ∧ core (profile a) < 1 ∧
      (Q.filter (· ∣ a/profile a)).prod id = a/profile a ∧
      (Q.filter (· ∣ a/profile a)).card ≤ r ∧
      (P.filter (· ∣ a/profile a)).card ≤ R ∧
      2+2*(δ/4) < core (profile a)+(P.filter (· ∣ a/profile a)).sum z₀ := by
    have ht := eSub ha
    obtain ⟨hs,su,sf,sr,over⟩ := retained a ht
    rw [sumEq _ ((filter_subset _ _).trans pq)]
    exact ⟨hs,su,whole a ht,(mem_filter.mp ha).2,sr,by linarith only [over,dp]⟩
  have paid := count s M U R r x (δ/4) (1/x^2) P Q E z₀ core profile
    mp hu ul x31 (Nat.floor_le (Real.exp_pos _).le) rp rr room roomr
    (by positivity) (by positivity) pq qr
    (fun q hq => (mem_filter.mp (pq hq)).2)
    (fun q hq => ⟨by rw [zEq q (pq hq)]; exact (mem_filter.mp hq).2.le,
      by rw [zEq q (pq hq)]; exact (price q (mem_filter.mp (pq hq)).1).2⟩)
    zNonneg coreN prof (eSub.trans src) bad
  change (δ/4/(1+δ/4))*(1/(4*J*η))*(1/x^2)*(E.card:ℝ) ≤ _ at paid
  have target (b : ℕ) (hb : b ∈ window s M) :
      core (profile b)+(P.filter (· ∣ b)).sum z₀ ≤ slowActualLoad M z b := by
    have bp : 0 < b := (Nat.zero_le s).trans_lt (mem_Ioc.mp hb).1
    rw [sumEq _ ((filter_subset _ _).trans pq)]
    exact (slow_actual_profile_load M U b P z um bp price pq).1
  have payment : (δ/4/(1+δ/4))*(1/(4*J*η))*(1/x^2)*(E.card:ℝ) ≤ K*n*x := by
    apply paid.trans
    apply le_trans _ budget
    apply sum_le_sum
    intro b hb
    exact max_le_max (sub_le_sub_right (target b (mem_filter.mp hb).1) 1) le_rfl
  have vp : 0 < V := by
    apply prod_pos
    intro q hq
    have q2 : (2:ℝ) ≤ q := by exact_mod_cast (mem_filter.mp hq).2.two_le
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have bp : 0 < B := by
    have lp : 0 < L/(26*(R:ℝ)) := by linarith only [room]
    dsimp [B]
    positivity
  have jp : 0 < J := by dsimp [J]; positivity
  have cuts := slow_low_rank_integer_cutoffs L (Real.exp (L/6)) r rr roomr le_rfl
  have lzp : 0 < Real.log (Z:ℝ) := Real.log_pos (Nat.one_lt_cast.mpr cuts.1)
  have mq : 0 ≤ reciprocalMass Q := sum_nonneg fun q _ => by positivity
  have ep : 0 < η := by dsimp [η]; positivity
  let α := (δ/4/(1+δ/4))*(1/(4*J*η))*(1/x^2)
  let β := (4*(1+δ/4)/(δ/4))*x^2*(J*η)
  have betaN : 0 ≤ β := by dsimp [β]; positivity
  have inverse : β*α=1 := by
    dsimp only [β,α]
    generalize hj : J = j
    generalize he : η = e
    have jn : j ≠ 0 := hj ▸ jp.ne'
    have en : e ≠ 0 := he ▸ ep.ne'
    field_simp [dp.ne',xp.ne',jn,en,show 1+δ/4 ≠ 0 by positivity]
    <;> ring
  have card : (E.card:ℝ) ≤ β*(K*n*x) := by
    calc
      (E.card:ℝ) = β*(α*(E.card:ℝ)) := by rw [← mul_assoc,inverse,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left payment betaN
  have cap (a : ℕ) (ha : a ∈ E) : slowActualLoad M z a ≤ 1+(r:ℝ) := by
    have ht := eSub ha
    have val := (slow_actual_profile_load M U a P z um (pos a ht) price pq).2
      (retained a ht).2.2.1
    rw [val]
    have sumCap : (Q.filter (· ∣ a/profile a)).sum z ≤
        ((Q.filter (· ∣ a/profile a)).card:ℝ) := by
      calc
        _ ≤ ∑ _q ∈ Q.filter (· ∣ a/profile a), (1:ℝ) :=
          sum_le_sum fun q hq => (price q (mem_filter.mp (mem_filter.mp hq).1).1).2
        _ = _ := by simp
    have rk : ((Q.filter (· ∣ a/profile a)).card:ℝ) ≤ (r:ℝ) := by
      exact_mod_cast (mem_filter.mp ha).2
    linarith only [sumCap,rk,(retained a ht).2.1]
  constructor
  · calc
      (∑ a ∈ E, slowActualLoad M z a) ≤ ∑ _a ∈ E, (1+(r:ℝ)) := sum_le_sum cap
      _ = (1+(r:ℝ))*(E.card:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ (1+(r:ℝ))*(β*(K*n*x)) := mul_le_mul_of_nonneg_left card (by positivity)
      _ = _ := by dsimp only [β]; simp only [mul_assoc]
  · intro a ha W S
    obtain ⟨ht,notE⟩ := mem_sdiff.mp ha
    have sr : S.card ≤ R := (retained a ht).2.2.2.1
    have sub : S ⊆ W := by
      intro q hq
      exact mem_filter.mpr ⟨pq (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩
    have rk : r < W.card := by
      apply lt_of_not_ge
      intro small
      exact notE (mem_filter.mpr ⟨ht,small⟩)
    have rough (q : ℕ) (hq : q ∈ W) : U < q :=
      (mem_filter.mp (mem_filter.mp hq).1).2
    have reserve := slow_insignificant_reserve W S U 4200 r R sub (by omega)
      rough rk sr le_rfl
    have gap : 4200 ≤ (W \ S).card := by rw [card_sdiff sub]; dsimp [r] at rk; omega
    have realRough (q : ℕ) (hq : q ∈ W) : Ureal < (q:ℝ) :=
      (Nat.floor_lt (Real.exp_pos _).le).mp (rough q hq)
    have u1 : 1 ≤ Ureal := by
      have floor := Nat.floor_le (Real.exp_pos (Real.log (M:ℝ)/(Real.exp x)^3)).le
      have two : (2:ℝ) ≤ U := by exact_mod_cast hu
      linarith only [floor,two]
    have realReserve : Ureal^4200 ≤ (((W \ S).prod id:ℕ):ℝ) := by
      calc
        Ureal^4200 ≤ Ureal^(W \ S).card := pow_le_pow_right₀ u1 gap
        _ = ∏ _q ∈ W \ S, Ureal := by rw [prod_const]
        _ ≤ ∏ q ∈ W \ S, (q:ℝ) := by
          apply Finset.prod_le_prod
          · intro q hq; exact le_trans zero_le_one u1
          · intro q hq; exact (realRough q (mem_sdiff.mp hq).1).le
        _ = _ := by simp only [Nat.cast_prod,id]
    have factor : (W \ S).prod id*S.prod id = a/profile a :=
      (prod_sdiff sub).trans (whole a ht)
    have size : ((W.prod id:ℕ):ℝ) ≤ (M:ℝ)/profile a := by
      rw [whole a ht]
      apply (le_div_iff₀ (by exact_mod_cast (prof a (pos a ht)).1)).mpr
      have ab : a ≤ M := by simpa only [zero_add] using (mem_Ioc.mp (src ht)).2
      exact_mod_cast (Nat.div_mul_le_self a (profile a)).trans ab
    have facR : (((S.prod id:ℕ):ℝ))*(((W \ S).prod id:ℕ):ℝ) = ((W.prod id:ℕ):ℝ) := by
      exact_mod_cast (show S.prod id*(W \ S).prod id=W.prod id by
        rw [mul_comm]; exact prod_sdiff sub)
    refine ⟨reserve,realReserve,factor,?_⟩
    apply (le_div_iff₀ (show 0 < Ureal^4200 by dsimp [Ureal]; positivity)).mpr
    calc
      ((S.prod id:ℕ):ℝ)*Ureal^4200 ≤
          ((S.prod id:ℕ):ℝ)*(((W \ S).prod id:ℕ):ℝ) :=
        mul_le_mul_of_nonneg_left realReserve (Nat.cast_nonneg _)
      _ = ((W.prod id:ℕ):ℝ) := facR
      _ ≤ _ := size

private theorem slow_eventual_actual_reserve_scales (A : ℝ) (a1 : 1 ≤ A) :
    ∀ᶠ x : ℝ in atTop, ∀ (M R : ℕ), 1 < M →
      Real.exp x-1 ≤ 2*Real.log (Real.log (M:ℝ)) →
      0 < R → (R:ℝ) ≤ A*Real.log x →
      let L := Real.log (M:ℝ)
      let Ureal := Real.exp (L/(Real.exp x)^3)
      let U := ⌊Ureal⌋₊
      U ≤ M ∧ 2 ≤ U ∧ 20 ≤ Real.log (U:ℝ) ∧
        3 ≤ L/(26*(R:ℝ)) ∧ 2 ≤ L/(12*(R+4200:ℕ)) := by
  have an : 0 ≤ A := by linarith only [a1]
  have cn : 0 ≤ 78*(A+4200)+1 := by positivity
  filter_upwards [slow_eventual_parameter_limits 1 (78*(A+4200)+1) zero_lt_one cn,
    eventually_ge_atTop (100:ℝ),eventually_ge_atTop (Real.exp 1)] with x limits x100 xe
  intro M R mp range rp rank L Ureal U
  have xp : 0 < x := by linarith only [x100]
  have mR : (1:ℝ) < M := by exact_mod_cast mp
  have lp : 0 < L := Real.log_pos mR
  have logx1 : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) xe
    simpa only [Real.log_exp] using h
  obtain ⟨_,cub,cut,_,_,_,_,_⟩ := limits L lp range
  have cub' : x^3 ≤ Real.exp x-1 := by simpa only [one_mul] using cub
  have x2 : 2 ≤ x^2 := by nlinarith only [x100,sq_nonneg (x-100)]
  have logL : x ≤ Real.log L := by
    have h := mul_le_mul_of_nonneg_right x2 xp.le
    nlinarith only [h,cub',range]
  have logLn : 0 ≤ Real.log L := xp.le.trans logL
  have b1 : 1 ≤ Real.exp x := Real.one_le_exp xp.le
  have rawLe : L/(Real.exp x)^3 ≤ L := div_le_self lp.le (one_le_pow₀ b1)
  have rawBig : 22 ≤ L/(Real.exp x)^3 := by
    calc
      (22:ℝ) ≤ Real.log L := by linarith only [x100,logL]
      _ ≤ (78*(A+4200)+1)*Real.log L :=
        le_mul_of_one_le_left logLn (by linarith only [a1])
      _ ≤ _ := cut
  have upper : Ureal ≤ (M:ℝ) := by
    calc
      Ureal ≤ Real.exp L := Real.exp_le_exp.mpr rawLe
      _ = (M:ℝ) := Real.exp_log (lt_trans zero_lt_one mR)
  have um : U ≤ M := by
    exact_mod_cast (Nat.floor_le (Real.exp_pos _).le).trans upper
  have e20 : 21 ≤ Real.exp (20:ℝ) := by linarith only [Real.add_one_le_exp (20:ℝ)]
  have twoe : 2*Real.exp (20:ℝ) ≤ Ureal := by
    calc
      2*Real.exp (20:ℝ) ≤ Real.exp 1*Real.exp 20 :=
        mul_le_mul_of_nonneg_right
          (by linarith only [Real.add_one_le_exp (1:ℝ)]) (Real.exp_pos _).le
      _ = Real.exp 21 := by rw [← Real.exp_add]; norm_num
      _ ≤ Ureal := Real.exp_le_exp.mpr (by linarith only [rawBig])
  have lo : Real.exp (20:ℝ) ≤ (U:ℝ) := by
    have fl : Ureal < (U:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [twoe,fl,e20]
  have hu : 2 ≤ U := by
    exact_mod_cast (show (2:ℝ) ≤ (U:ℝ) by linarith only [lo,e20])
  have ul : 20 ≤ Real.log (U:ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 20) lo
    simpa only [Real.log_exp] using h
  have rr : (0:ℝ) < (R+4200:ℕ) := by positivity
  have rb : ((R+4200:ℕ):ℝ) ≤ (A+4200)*Real.log x := by
    push_cast
    nlinarith only [rank,logx1]
  have logxL : Real.log x ≤ Real.log L :=
    (by linarith only [Real.log_le_sub_one_of_pos xp] : Real.log x ≤ x).trans logL
  have big : 78*((R+4200:ℕ):ℝ) ≤ L := by
    calc
      _ ≤ 78*((A+4200)*Real.log x) := mul_le_mul_of_nonneg_left rb (by norm_num)
      _ = (78*(A+4200))*Real.log x := by ring
      _ ≤ (78*(A+4200))*Real.log L :=
        mul_le_mul_of_nonneg_left logxL (by positivity)
      _ ≤ (78*(A+4200)+1)*Real.log L := by nlinarith only [logLn]
      _ ≤ L/(Real.exp x)^3 := cut
      _ ≤ L := rawLe
  have rR : (0:ℝ) < R := by exact_mod_cast rp
  refine ⟨um,hu,ul,?_,?_⟩
  · apply (le_div_iff₀ (show 0 < 26*(R:ℝ) by positivity)).mpr
    have cmp : (R:ℝ) ≤ (R+4200:ℕ) := by exact_mod_cast Nat.le_add_right R 4200
    nlinarith only [big,cmp]
  · apply (le_div_iff₀ (show 0 < 12*((R+4200:ℕ):ℝ) by positivity)).mpr
    nlinarith only [big,rr]

set_option maxHeartbeats 300000 in
/-- §6, final two paragraphs and (9), applied to the actual retained
source.  All quantitative inputs here are the preceding §5 source and
penalty budgets: total rank O(x), significant rank O(log x), the two
reciprocal masses, and the actual unsaturated penalty O(n x).

For every fixed δ, the order is first x = log(1+t) → ∞ uniformly over
t = exp x-1 ≤ 2 log log M, then the error tolerance tends to zero.
No target rank bound or assumed source-to-target transfer is an input. -/
theorem slow_eventual_actual_low_rank_full_price_reserve
    (C₀ K δ ε : ℝ) (c1 : 1 ≤ C₀) (kp : 0 < K)
    (dp : 0 < δ) (du : δ ≤ 1) (ep : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ (s M R : ℕ) (A T : Finset ℕ) (z : ℕ → ℝ),
      let Ureal := Real.exp (Real.log (M:ℝ)/(Real.exp x)^3)
      let U := ⌊Ureal⌋₊
      let profile := slowActualProfile U
      let core := slowActualLoad U z
      let Q := (primesTo M).filter (fun p => U < p)
      let P := Q.filter (fun q => 1/x^2 < z q)
      1 < M → Real.exp x-1 ≤ 2*Real.log (Real.log (M:ℝ)) →
      0 < R → (R:ℝ) ≤ C₀*Real.log x →
      reciprocalMass P ≤ C₀*Real.log x → reciprocalMass Q ≤ C₀*x →
      (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) → T ⊆ A → A ⊆ window 0 M →
      (∀ a ∈ T, (profile a)^2 ≤ M ∧ core (profile a) < 1 ∧
        (∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a) ∧
        ((Q.filter (· ∣ a/profile a)).card:ℝ) ≤ C₀*x ∧
        (P.filter (· ∣ a/profile a)).card ≤ R ∧
        2+δ < slowActualLoad M z a) →
      (∑ b ∈ (window s M).filter (fun b => core (profile b) < 1),
        max (slowActualLoad M z b-1) 0) ≤ K*(A.card:ℝ)*x →
      let E := T.filter (fun a => (Q.filter (· ∣ a/profile a)).card ≤ R+4200)
      (∑ a ∈ E, slowActualLoad M z a) ≤ ε*(A.card:ℝ) ∧
      ∀ a ∈ T \ E,
        let W := Q.filter (· ∣ a/profile a)
        let S := P.filter (· ∣ a/profile a)
        U^4200 ≤ (W \ S).prod id ∧
        Ureal^4200 ≤ (((W \ S).prod id:ℕ):ℝ) ∧
        (W \ S).prod id*S.prod id = a/profile a ∧
        ((S.prod id:ℕ):ℝ) ≤ (M:ℝ)/profile a/Ureal^4200 := by
  classical
  obtain ⟨C,cp,finite⟩ := slow_actual_low_rank_full_price_reserve
  let D := Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
  let H := (C₀+4201)*(4*(1+δ/4)/(δ/4))*K
  have cn : 0 ≤ C₀ := by linarith only [c1]
  have hp : 0 < H := by dsimp [H]; positivity
  have Dp : 0 < D := Real.exp_pos _
  have ap : 1 ≤ C₀+4200 := by linarith only [c1]
  have small := slow_eventual_low_rank_error (C₀+4200) C D (ε/H) 4
    ap cp.le Dp (div_pos ep hp)
  filter_upwards [small,slow_eventual_actual_reserve_scales C₀ c1,
    eventually_ge_atTop (100:ℝ),eventually_ge_atTop (Real.exp 1),
    eventually_ge_atTop (2*C₀/δ)] with x error scales x100 xe xdelta
  intro s M R A T z Ureal U profile core Q P mp range rp Rb μP μQ price sub src retained budget E
  let r := R+4200
  let L := Real.log (M:ℝ)
  let Z := ⌊Real.exp (L/(12*(r:ℝ)))⌋₊
  let V := ∏ q ∈ primesTo U, (1-1/(q:ℝ))
  let B := 14/(L/(26*(R:ℝ)))*Real.exp (reciprocalMass P)
  let J := C*(2:ℝ)^R*Real.exp (reciprocalMass P)+288*B*(1+1/Real.log 2)/V
  let η := (Real.exp (-L/12)+(1+reciprocalMass Q)^r*Real.log 4/Real.log Z*Real.exp 1)/V
  obtain ⟨um,hu,ul,room,roomr⟩ := scales M R mp range rp Rb
  have xp : 0 < x := by linarith only [x100]
  have x1 : 1 ≤ x := by linarith only [x100]
  have logx1 : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) xe
    simpa only [Real.log_exp] using h
  have logxn : 0 ≤ Real.log x := by linarith only [logx1]
  have logxx : Real.log x ≤ x := by linarith only [Real.log_le_sub_one_of_pos xp]
  have rr : 0 < r := by dsimp [r]; omega
  have lp : 0 < L := Real.log_pos (by exact_mod_cast mp)
  have vp : 0 < V := by
    apply prod_pos
    intro q hq
    have q2 : (2:ℝ) ≤ q := by exact_mod_cast (mem_filter.mp hq).2.two_le
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have logUp : 0 < Real.log (U:ℝ) := by linarith only [ul]
  have invV : 1/V ≤ D*L/(Real.exp x)^3 := by
    have mert := prime_mertens_product_lower U hu
    change 1/Real.log (U:ℝ) ≤ D*V at mert
    have base : 1/V ≤ D*Real.log (U:ℝ) := by
      apply (div_le_iff₀ vp).mpr
      have h := (div_le_iff₀ logUp).mp mert
      calc
        (1:ℝ) ≤ (D*V)*Real.log (U:ℝ) := h
        _ = (D*Real.log (U:ℝ))*V := by ring
    have upper : Real.log (U:ℝ) ≤ L/(Real.exp x)^3 := by
      have up : 0 < U := lt_of_lt_of_le (by decide : 0 < 2) hu
      have h := Real.log_le_log (Nat.cast_pos.mpr up)
        (Nat.floor_le (Real.exp_pos _).le)
      simpa only [Ureal,Real.log_exp] using h
    calc
      1/V ≤ D*Real.log (U:ℝ) := base
      _ ≤ D*(L/(Real.exp x)^3) := mul_le_mul_of_nonneg_left upper Dp.le
      _ = _ := by ring
  have rb : (r:ℝ) ≤ (C₀+4200)*Real.log x := by
    dsimp [r]
    push_cast
    nlinarith only [Rb,logx1]
  have RP : (R:ℝ) ≤ (C₀+4200)*Real.log x := by
    nlinarith only [Rb,logxn]
  have mP : reciprocalMass P ≤ (C₀+4200)*Real.log x := by
    nlinarith only [μP,logxn]
  have mQ : reciprocalMass Q ≤ (C₀+4200)*x := by
    nlinarith only [μQ,xp]
  have cuts := slow_low_rank_integer_cutoffs L (Real.exp (L/6)) r rr roomr le_rfl
  have zp : 0 < Real.log (Z:ℝ) := Real.log_pos (Nat.one_lt_cast.mpr cuts.1)
  have mPn : 0 ≤ reciprocalMass P := sum_nonneg fun q _ => by positivity
  have mQn : 0 ≤ reciprocalMass Q := sum_nonneg fun q _ => by positivity
  have err := error L V (Z:ℝ) (reciprocalMass P) (reciprocalMass Q) R r
    lp vp zp mPn mQn rp rr RP rb mP mQ invV cuts.2.2.1
  change x^4*J*η ≤ ε/H at err
  have tailSmall : C₀/x ≤ δ/2 := by
    apply (div_le_iff₀ xp).mpr
    have h := (div_le_iff₀ dp).mp xdelta
    linarith only [h]
  have actualRetained (a : ℕ) (ha : a ∈ T) :
      (profile a)^2 ≤ M ∧ core (profile a) < 1 ∧
      (∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a) ∧
      (P.filter (· ∣ a/profile a)).card ≤ R ∧
      2+δ/2 < core (profile a)+(P.filter (· ∣ a/profile a)).sum z := by
    obtain ⟨hs,su,sf,total,sig,over⟩ := retained a ha
    let W := Q.filter (· ∣ a/profile a)
    let S := P.filter (· ∣ a/profile a)
    have ps : P ⊆ Q := filter_subset _ _
    have sw : S ⊆ W := by
      intro q hq
      exact mem_filter.mpr ⟨ps (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩
    have cheap (q : ℕ) (hq : q ∈ W \ S) : z q ≤ 1/x^2 := by
      have qw := (mem_sdiff.mp hq).1
      have notS := (mem_sdiff.mp hq).2
      apply le_of_not_gt
      intro high
      exact notS (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp qw).1,high⟩,
        (mem_filter.mp qw).2⟩)
    have tail : (W \ S).sum z ≤ δ/2 := by
      calc
        (W \ S).sum z ≤ ∑ _q ∈ W \ S, (1/x^2) := sum_le_sum cheap
        _ = ((W \ S).card:ℝ)*(1/x^2) := by simp
        _ ≤ (W.card:ℝ)*(1/x^2) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast card_le_card (sdiff_subset : W \ S ⊆ W)) (by positivity)
        _ ≤ (C₀*x)*(1/x^2) := mul_le_mul_of_nonneg_right total (by positivity)
        _ = C₀/x := by field_simp [xp.ne'] <;> ring
        _ ≤ δ/2 := tailSmall
    have ap : 0 < a := (mem_Ioc.mp (src (sub ha))).1
    have val := (slow_actual_profile_load M U a P z um ap price ps).2 sf
    have sumSplit : (W \ S).sum z+S.sum z=W.sum z := sum_sdiff sw
    refine ⟨hs,su,sf,sig,?_⟩
    change slowActualLoad M z a = core (profile a)+W.sum z at val
    change 2+δ/2 < core (profile a)+S.sum z
    linarith only [val,sumSplit,tail,over]
  have result := finite s M R x δ K (A.card:ℝ) T z mp um hu ul
    (by linarith only [x100]) rp room roomr dp price (sub.trans src) actualRetained budget
  change (∑ a ∈ E, slowActualLoad M z a) ≤
      (1+(r:ℝ))*(4*(1+δ/4)/(δ/4))*x^2*(J*η)*(K*(A.card:ℝ)*x) ∧ _ at result
  have factorBound : 1+(r:ℝ) ≤ (C₀+4201)*x := by
    have h := mul_le_mul_of_nonneg_left logxx cn
    dsimp [r]
    push_cast
    nlinarith only [Rb,h,x1]
  have jp : 0 < J := by
    have bp : 0 < B := by
      have h : 0 < L/(26*(R:ℝ)) := by linarith only [room]
      dsimp [B]
      positivity
    dsimp [J]
    positivity
  have ηp : 0 < η := by dsimp [η]; positivity
  refine ⟨?_,result.2⟩
  calc
    (∑ a ∈ E, slowActualLoad M z a) ≤
        (1+(r:ℝ))*(4*(1+δ/4)/(δ/4))*x^2*(J*η)*(K*(A.card:ℝ)*x) := result.1
    _ = (1+(r:ℝ))*((4*(1+δ/4)/(δ/4))*x^2*(J*η)*(K*(A.card:ℝ)*x)) := by
      simp only [mul_assoc]
    _ ≤ ((C₀+4201)*x)*((4*(1+δ/4)/(δ/4))*x^2*(J*η)*(K*(A.card:ℝ)*x)) :=
      mul_le_mul_of_nonneg_right factorBound (by positivity)
    _ = (H*(A.card:ℝ))*(x^4*J*η) := by
      dsimp only [H]
      generalize J = j
      generalize η = e
      ring
    _ ≤ (H*(A.card:ℝ))*(ε/H) := mul_le_mul_of_nonneg_left err (by positivity)
    _ = ε*(A.card:ℝ) := by field_simp [hp.ne'] <;> ring

/-- §3: the actual floored small-prime cutoff satisfies all source sieve
scales uniformly in the original deficit range. -/
theorem slow_eventual_actual_source_cutoff :
    ∀ᶠ x : ℝ in atTop, ∀ M : ℕ, 1 < M →
      Real.exp x-1 ≤ 2*Real.log (Real.log (M:ℝ)) →
      let U := ⌊Real.exp (Real.log (M:ℝ)/(Real.exp x)^3)⌋₊
      U ≤ M ∧ 2 ≤ U ∧ 20 ≤ Real.log (U:ℝ) := by
  filter_upwards [slow_eventual_actual_reserve_scales 1 le_rfl,
    eventually_ge_atTop (Real.exp 1)] with x scales xe
  intro M mp range U
  have logx : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) xe
    simpa only [Real.log_exp] using h
  obtain ⟨um,hu,ul,_,_⟩ := scales M 1 mp range (by decide)
    (by simpa only [Nat.cast_one,one_mul] using logx)
  exact ⟨um,hu,ul⟩

end
end Erdos708
