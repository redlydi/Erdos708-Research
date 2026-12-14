import Erdos708.CentralSeparation
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Powerset

namespace Erdos708
open Finset

/-- Arbitrarily large clusters of primes in a multiplicative interval
whose squared endpoint ratio is less than two. Instead of the prime
number theorem, group the cubes of primes into dyadic intervals and
use the divergence of the prime reciprocal series. -/
theorem prime_square_clusters (ell : ℕ) :
    ∃ P : Finset ℕ, P.card = ell ∧ (∀ p ∈ P, p.Prime) ∧
      ∀ p ∈ P, ∀ q ∈ P, q^2 < 2*p^2 := by
  classical
  apply Classical.byContradiction
  intro no
  let key := fun p : Nat.Primes => Nat.log 2 ((p.val)^3)
  let dyad := fun p : Nat.Primes => Nat.log 2 p.val
  have keyRange (p : Nat.Primes) : 3*dyad p ≤ key p ∧ key p < 3*dyad p+3 := by
    have hp : p.val ≠ 0 := p.prop.ne_zero
    have lo := Nat.pow_log_le_self 2 hp
    have hi := Nat.lt_pow_succ_log_self (by decide : 1<2) p.val
    have a : 2^(3*dyad p) ≤ p.val^3 := by
      rw [Nat.mul_comm 3, pow_mul]
      exact Nat.pow_le_pow_left lo 3
    have b : p.val^3 < 2^(3*dyad p+3) := by
      rw [show 3*dyad p+3 = (dyad p+1)*3 by omega,pow_mul]
      exact (Nat.pow_lt_pow_iff_left (by decide : (3:ℕ)≠0)).mpr hi
    exact ⟨Nat.le_log_of_pow_le (by decide) a,
      Nat.log_lt_of_lt_pow (pow_ne_zero _ hp) b⟩
  have cluster (S : Finset Nat.Primes) (j : ℕ) :
      (S.filter (fun p => key p=j)).card ≤ ell := by
    let T := S.filter (fun p => key p=j)
    apply le_of_not_gt
    intro h
    change ell<T.card at h
    obtain ⟨U,us,uc⟩ := exists_subset_card_eq h.le
    let P := U.image Subtype.val
    have pc : P.card=ell := (card_image_of_injective U Subtype.val_injective).trans uc
    have pp : ∀ p ∈ P, p.Prime := by
      intro p hp
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
      exact a.prop
    have close : ∀ p ∈ P, ∀ q ∈ P, q^2<2*p^2 := by
      intro p hp q hq
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
      have ka := (mem_filter.mp (us ha)).2
      have kb := (mem_filter.mp (us hb)).2
      have lo := Nat.pow_log_le_self 2 (pow_ne_zero 3 a.prop.ne_zero)
      have hi := Nat.lt_pow_succ_log_self (by decide : 1<2) (b.val^3)
      change 2^key a ≤ a.val^3 at lo
      change b.val^3 < 2^(key b+1) at hi
      rw [ka] at lo
      rw [kb,show (2:ℕ)^(j+1)=2^j*2 from pow_succ _ _] at hi
      have cube : b.val^3 < 2*a.val^3 := by omega
      change b.val^2 < 2*a.val^2
      apply lt_of_not_ge
      intro big
      have ab : a.val≤b.val := by
        apply le_of_not_gt
        intro e
        have sqle := Nat.pow_le_pow_left e.le 2
        have ap : 0<a.val^2 := pow_pos a.prop.pos _
        omega
      have prod : 2*a.val^3≤b.val^3 := by
        calc
          _ = (2*a.val^2)*a.val := by ring
          _ ≤ b.val^2*b.val := Nat.mul_le_mul big ab
          _ = _ := by ring
      exact (not_lt_of_ge prod) cube
    exact no ⟨P,pc,pp,close⟩
  have dyadCard (S : Finset Nat.Primes) (k : ℕ) :
      (S.filter (fun p => dyad p=k)).card ≤ 3*ell := by
    let T := S.filter (fun p => dyad p=k)
    let J := Icc (3*k) (3*k+2)
    have maps (p : Nat.Primes) (hp : p∈T) : key p∈J := by
      have e := (mem_filter.mp hp).2
      have h := keyRange p
      rw [e] at h
      exact mem_Icc.mpr ⟨h.1,by omega⟩
    have part := sum_fiberwise_of_maps_to maps (fun _ => (1:ℕ))
    simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at part
    change (∑ j∈J,(T.filter (fun p => key p=j)).card)=T.card at part
    have jc : J.card=3 := by simp [J]; omega
    calc
      _ = ∑ j∈J,(T.filter (fun p => key p=j)).card := part.symm
      _ ≤ ∑ _j∈J,ell := sum_le_sum (fun j _ => cluster T j)
      _ = 3*ell := by simp [jc,Nat.mul_comm]
  apply Nat.Primes.not_summable_one_div
  apply summable_of_sum_le (c:=6*(ell:ℝ)) (fun p => by positivity)
  intro S
  have part := sum_fiberwise_of_maps_to (s:=S) (t:=S.image dyad)
    (g:=dyad) (fun p hp => mem_image_of_mem dyad hp) (fun p => (1:ℝ)/(p:ℝ))
  rw [← part]
  calc
    _ ≤ ∑ k∈S.image dyad, (3*(ell:ℝ))*((1:ℝ)/2)^k := by
      apply sum_le_sum
      intro k hk
      let T := S.filter (fun p => dyad p=k)
      have hcard : (T.card:ℝ)≤3*(ell:ℝ) := by exact_mod_cast dyadCard S k
      calc
        _ ≤ ∑ _p∈T, ((1:ℝ)/2)^k := by
          apply sum_le_sum
          intro p hp
          have h := Nat.pow_log_le_self 2 p.prop.ne_zero
          change 2^dyad p ≤ p.val at h
          rw [(mem_filter.mp hp).2] at h
          have hr : (2:ℝ)^k ≤ (p:ℝ) := by exact_mod_cast h
          rw [div_pow,one_pow]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) hr
        _ ≤ _ := by
          simp only [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (3*(ell:ℝ))*∑ k∈S.image dyad, ((1:ℝ)/2)^k := by rw [mul_sum]
    _ ≤ 6*(ell:ℝ) := by
      have h := summable_geometric_two.sum_le_tsum (S.image dyad) (fun k _ => by positivity)
      rw [tsum_geometric_two] at h
      linarith only [mul_le_mul_of_nonneg_left h (show 0≤3*(ell:ℝ) by positivity)]

private theorem pair_factorization (P T : Finset ℕ) (pr : ∀ p∈P,p.Prime)
    (ht : T∈P.powersetCard 2) (p : ℕ) :
    (T.prod id).factorization p = if p∈T then 1 else 0 := by
  obtain ⟨sub,card⟩ := mem_powersetCard.mp ht
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp card
  have ap := pr a (sub (by simp))
  have bp := pr b (sub (by simp))
  rw [prod_insert (by simpa using ne),prod_singleton]
  change (a*b).factorization p=_
  rw [Nat.factorization_mul ap.ne_zero bp.ne_zero,Finsupp.add_apply,ap.factorization,bp.factorization]
  by_cases e : p=a
  · subst p
    simp [Finsupp.single_apply,ne,Ne.symm ne]
  · by_cases f : p=b
    · subst p
      simp [Finsupp.single_apply,ne,Ne.symm ne]
    · simp [Finsupp.single_apply,e,f,Ne.symm e,Ne.symm f]

/-- The exact construction of §8, with the source set made of all
unordered products of distinct primes, and the centre equal to its
full product. No prime-level profile is assumed. -/
theorem prime_pair_cover_separation (ell : ℕ) (he : 2≤ell) :
    ∃ A : Finset ℕ, ∃ M s : ℕ,
      A.card=ell.choose 2 ∧ M∈A ∧ (∀ a∈A,2≤a ∧ a≤M) ∧
      tau A (window s M)=1 ∧ H M A (window s M)=1+ell*(ell-2) := by
  classical
  obtain ⟨P,pc,pr,cluster⟩ := prime_square_clusters ell
  let T := P.powersetCard 2
  let A := T.image (fun S => S.prod id)
  have inj : Set.InjOn (fun S : Finset ℕ => S.prod id) (↑T) := by
    intro S hs U hu eq
    ext p
    have h := congrArg (fun a : ℕ => a.factorization p) eq
    change (S.prod id).factorization p=(U.prod id).factorization p at h
    rw [pair_factorization P S pr hs p,pair_factorization P U pr hu p] at h
    by_cases a : p∈S <;> by_cases b : p∈U <;> simp_all
  have ac : A.card=ell.choose 2 := by
    rw [show A.card=T.card from card_image_of_injOn inj,show T.card=P.card.choose 2 from card_powersetCard _ _,pc]
  have tn : T.Nonempty := powersetCard_nonempty.mpr (pc ▸ he)
  have an : A.Nonempty := tn.image _
  let M := A.max' an
  have mA : M∈A := max'_mem _ _
  have repr (a : ℕ) (ha : a∈A) : ∃ x∈P,∃ y∈P,x≠y ∧ a=x*y := by
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ha
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hs
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp card
    exact ⟨x,sub (by simp),y,sub (by simp),ne,by simp [prod_insert,ne]⟩
  have bounds (a : ℕ) (ha : a∈A) : 2≤a ∧ a≤M := by
    obtain ⟨x,hx,y,hy,_,eq⟩ := repr a ha
    exact ⟨by rw [eq]; have h := (pr x hx).two_le; have g := (pr y hy).two_le; nlinarith,
      le_max' A a ha⟩
  have pn : P.Nonempty := card_pos.mp (by omega)
  let r := P.max' pn
  have rP : r∈P := max'_mem _ _
  have mBound : M≤r^2 := by
    obtain ⟨x,hx,y,hy,_,eq⟩ := repr M mA
    rw [eq,pow_two]
    exact Nat.mul_le_mul (le_max' P x hx) (le_max' P y hy)
  have dist (p : ℕ) (hp : p∈P) (q : ℕ) (hq : q∈P) : M<2*(p*q) := by
    rcases le_total p q with h|h
    · have a := cluster p hp r rP
      have b := Nat.mul_le_mul_left p h
      nlinarith
    · have a := cluster q hq r rP
      have b := Nat.mul_le_mul_right q h
      nlinarith
  have pairmem (p q : ℕ) (hp : p∈P) (hq : q∈P) (ne : p≠q) : p*q∈A := by
    have ht : ({p,q}:Finset ℕ)∈T := mem_powersetCard.mpr
      ⟨by simp [insert_subset,hp,hq],card_eq_two.mpr ⟨p,q,ne,rfl⟩⟩
    exact mem_image.mpr ⟨{p,q},ht,by simp [prod_insert,ne]⟩
  let c := A.prod id
  have cpos : 0<c := by
    dsimp [c]
    exact prod_pos (fun a ha => (show (0:ℕ)<2 by decide).trans_le (bounds a ha).1)
  have cp : M≤c := Nat.le_of_dvd cpos (dvd_prod_of_mem id mA)
  let s := c-(M/2+1)
  have cm := (bounds M mA).1
  have hc : c∈window s M := by
    change c∈Ioc s (s+M)
    apply mem_Ioc.mpr
    dsimp [s]
    omega
  have base (p : ℕ) (hp : p∈P) : p≤M ∧ p∣c := by
    have ec : (P.erase p).Nonempty := card_pos.mp (by rw [card_erase_of_mem hp]; omega)
    obtain ⟨q,hq⟩ := ec
    have pq := pairmem p q hp (mem_of_mem_erase hq) (mem_erase.mp hq).1.symm
    have d : p∣p*q := dvd_mul_right _ _
    exact ⟨(Nat.le_of_dvd (Nat.mul_pos (pr p hp).pos (pr q (mem_of_mem_erase hq)).pos) d).trans
      (bounds _ pq).2,d.trans (dvd_prod_of_mem id pq)⟩
  have profile (p : ℕ) (hp : p∈P) : countLevel A p=ell-1 := by
    have eq : A.filter (p∣·) = (P.erase p).image (fun q=>p*q) := by
      ext a
      constructor
      · intro ha
        obtain ⟨ha,div⟩ := mem_filter.mp ha
        obtain ⟨x,hx,y,hy,ne,rfl⟩ := repr a ha
        rcases (pr p hp).dvd_mul.mp div with d|d
        · have e := (Nat.prime_dvd_prime_iff_eq (pr p hp) (pr x hx)).mp d
          subst x
          exact mem_image.mpr ⟨y,mem_erase.mpr ⟨ne.symm,hy⟩,rfl⟩
        · have e := (Nat.prime_dvd_prime_iff_eq (pr p hp) (pr y hy)).mp d
          subst y
          exact mem_image.mpr ⟨x,mem_erase.mpr ⟨ne,hx⟩,Nat.mul_comm _ _⟩
      · intro ha
        obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
        exact mem_filter.mpr ⟨pairmem p q hp (mem_of_mem_erase hq)
          (mem_erase.mp hq).1.symm,dvd_mul_right _ _⟩
    unfold countLevel
    rw [eq,card_image_of_injective _ (fun a b e=>Nat.eq_of_mul_eq_mul_left (pr p hp).pos e),
      card_erase_of_mem hp,pc]
  have other (p : ℕ) (hp : p.Prime) (j : ℕ) (hj : 0<j) (_ : p^j≤M)
      (bad : ¬(p∈P ∧ j=1)) : countLevel A (p^j)=0 := by
    unfold countLevel
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_not_mem.mpr
    intro a ha
    obtain ⟨ha,d⟩ := mem_filter.mp ha
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ha
    have pos : S.prod id ≠ 0 := by
      exact (Nat.zero_lt_of_lt (show 0<S.prod id from prod_pos
        (fun q hq => (pr q ((mem_powersetCard.mp hs).1 hq)).pos))).ne'
    have le := (hp.pow_dvd_iff_le_factorization pos).mp d
    rw [pair_factorization P S pr hs p] at le
    by_cases h : p∈S
    · rw [if_pos h] at le
      exact bad ⟨(mem_powersetCard.mp hs).1 h,by omega⟩
    · simp [h] at le
      omega
  have close (b : ℕ) (hb : b∈window s M) (p : ℕ) (hp : p∈P)
      (q : ℕ) (hq : q∈P) (_ : p≠q) : b-c<p*q ∧ c-b<p*q := by
    have h := mem_Ioc.mp hb
    change s<b ∧ b≤s+M at h
    have d := dist p hp q hq
    dsimp [s] at h
    omega
  have sep := central_prime_level_separation A P s M c (ell-1) an pn (by omega)
    bounds hc (dvd_rfl) (fun p hp => ⟨pr p hp,(base p hp).1,(base p hp).2⟩)
    profile other close
  exact ⟨A,M,s,ac,mA,bounds,sep.1,by rw [sep.2,pc,show ell-1-1=ell-2 by omega]⟩

end Erdos708
