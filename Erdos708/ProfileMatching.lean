import Erdos708.Deficit
import Erdos708.DivisorGrowth
import Mathlib.Tactic.Ring

namespace Erdos708
open Finset
open scoped Classical
noncomputable section

/-- An exponent vector labels a profile directly, without choosing an
auxiliary alphabet of small primes to encode it by a single integer. -/
def intervalProfile (S : Finset ℕ) (a p : ℕ) : ℕ :=
  if p ∈ S then a.factorization p else 0

def intervalProfileLoss (S : Finset ℕ) (M s : ℕ) : ℕ :=
  ∑ v ∈ (window 0 M).image (intervalProfile S),
    (((window 0 M).filter (fun a => intervalProfile S a = v)).card -
     ((window s M).filter (fun a => intervalProfile S a = v)).card)

set_option maxHeartbeats 2000000 in
private theorem match_profiles (A S : Finset ℕ) (M s : ℕ) (inside : A ⊆ window 0 M) :
    ∃ F ⊆ window s M, F.card ≤ A.card ∧ A.card - F.card ≤ intervalProfileLoss S M s ∧
      ∀ p ∈ S, p.Prime → ∀ j : ℕ, countLevel A (p^j) ≤ countLevel F (p^j) + (A.card-F.card) := by
  let g := intervalProfile S
  let V := (window 0 M).image g
  let X := fun v => A.filter (fun a => g a = v)
  let Y := fun v => (window s M).filter (fun b => g b = v)
  have select (v : ℕ → ℕ) : ∃ E ⊆ Y v, E.card = min (X v).card (Y v).card :=
    exists_subset_card_eq (min_le_right _ _)
  choose E sub size using select
  let F := V.biUnion E
  have mem (v : ℕ → ℕ) (b : ℕ) (hb : b ∈ E v) : b ∈ window s M ∧ g b = v :=
    mem_filter.mp (sub v hb)
  have dis : (↑V : Set (ℕ → ℕ)).PairwiseDisjoint E := by
    intro v _ w _ ne
    apply disjoint_left.mpr
    intro b hv hw
    exact ne ((mem v b hv).2.symm.trans (mem w b hw).2)
  have maps : A.toSet.MapsTo g V := fun a ha => mem_image_of_mem g (inside ha)
  have ac : A.card = ∑ v ∈ V, (X v).card := card_eq_sum_card_fiberwise maps
  have fc : F.card = ∑ v ∈ V, (E v).card := card_biUnion dis
  have le : F.card ≤ A.card := by
    rw [fc,ac]
    exact sum_le_sum (fun v _ => (size v).le.trans (min_le_left _ _))
  refine ⟨F,?_,le,?_,?_⟩
  · intro b hb
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hb
    exact (mem v b hv).1
  · apply Nat.sub_le_iff_le_add'.mpr
    rw [ac,fc]
    unfold intervalProfileLoss
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro v _
    have h : (X v).card ≤ ((window 0 M).filter (fun a => g a = v)).card :=
      card_le_card (filter_subset_filter _ inside)
    rw [size]
    change (X v).card ≤ min (X v).card (Y v).card +
      (((window 0 M).filter (fun a => g a = v)).card - (Y v).card)
    omega
  intro p hp pp j
  let bad := fun a : ℕ => ¬p^j ∣ a
  have cmp : (F.filter bad).card ≤ (A.filter bad).card := by
    have both : (A.filter bad).toSet.MapsTo g V :=
      fun a ha => maps (mem_filter.mp ha).1
    unfold F
    rw [filter_biUnion,card_biUnion (show (↑V : Set (ℕ → ℕ)).PairwiseDisjoint
      (fun v => (E v).filter bad) from fun i hi k hk ne =>
        (dis hi hk ne).mono (filter_subset _ _) (filter_subset _ _)),
      card_eq_sum_card_fiberwise both]
    apply sum_le_sum
    intro v _
    by_cases ne : ((E v).filter bad).Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp ne]
    obtain ⟨b,hb⟩ := ne
    obtain ⟨eb,nd⟩ := mem_filter.mp hb
    obtain ⟨bi,bv⟩ := mem v b eb
    refine (card_filter_le _ _).trans ((size v).le.trans ((min_le_left _ _).trans (card_le_card ?_)))
    intro a ha
    obtain ⟨aa,av⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨aa,?_⟩,av⟩
    intro dv
    have eq := congrFun (av.trans bv.symm) p
    simp only [g,intervalProfile,if_pos hp] at eq
    apply nd
    rw [pp.pow_dvd_iff_le_factorization (Nat.zero_lt_of_lt (mem_Ioc.mp bi).1).ne',← eq]
    exact (pp.pow_dvd_iff_le_factorization (mem_Ioc.mp (inside aa)).1.ne').mp dv
  have a := filter_card_add_filter_neg_card_eq_card (s := A) (p := fun b => p^j ∣ b)
  have b := filter_card_add_filter_neg_card_eq_card (s := F) (p := fun b => p^j ∣ b)
  unfold countLevel
  dsimp [bad] at cmp
  omega

set_option maxHeartbeats 2000000 in
/-- Interval transport §5, Theorem 6. Active rows are exactly those with
a nontrivial S-part. The support outside S counts distinct residual primes. -/
theorem tau_le_profile_transport (A S : Finset ℕ) (M s : ℕ)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) :
    tau A (window s M) ≤
      (A.filter (fun a => (a.primeFactors ∩ S).Nonempty)).card +
      (∑ a ∈ A, (a.primeFactors \ S).card) + (S.card-1)*intervalProfileLoss S M s := by
  let U := A.filter (fun a => (a.primeFactors ∩ S).Nonempty)
  have inside : U ⊆ window 0 M := by
    intro a ha
    simpa [window] using bounds a (mem_filter.mp ha).1
  obtain ⟨F,sub,fc,loss,matchP⟩ := match_profiles U S M s inside
  let n := U.card-F.card
  let P := primesTo M
  let out := fun p => (A.filter (fun a => p ∈ a.primeFactors \ S)).card
  have step (p : ℕ) (hp : p ∈ P) :
      (exponentsTo M p).sup (fun j => countLevel A (p^j) - countLevel F (p^j)) ≤
      out p + (if p ∈ S then n else 0) := by
    have pp := (mem_filter.mp hp).2
    apply Finset.sup_le
    intro j hj
    have jp : 1 ≤ j := (mem_Icc.mp (mem_filter.mp hj).1).1
    have dvd (a : ℕ) (ha : a ∈ A.filter (p^j ∣ ·)) : p ∈ a.primeFactors := by
      obtain ⟨aa,dv⟩ := mem_filter.mp ha
      exact Nat.mem_primeFactors.mpr ⟨pp,(dvd_pow_self p (by omega : j ≠ 0)).trans dv,
        (bounds a aa).1.ne'⟩
    by_cases ps : p ∈ S
    · have src : countLevel A (p^j) ≤ countLevel U (p^j) := by
        apply card_le_card
        intro a ha
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp ha).1,
          ⟨p,mem_inter.mpr ⟨dvd a ha,ps⟩⟩⟩,(mem_filter.mp ha).2⟩
      rw [if_pos ps]
      exact le_trans (Nat.sub_le_iff_le_add'.mpr (src.trans (matchP p ps pp j))) (Nat.le_add_left _ _)
    · have src : countLevel A (p^j) ≤ out p := by
        apply card_le_card
        intro a ha
        exact mem_filter.mpr ⟨(mem_filter.mp ha).1,mem_sdiff.mpr ⟨dvd a ha,ps⟩⟩
      exact (Nat.sub_le _ _).trans (src.trans (Nat.le_add_right _ _))
  have ext : ∑ p ∈ P, out p ≤ ∑ a ∈ A, (a.primeFactors \ S).card := by
    calc
      _ = ∑ p ∈ P, ∑ a ∈ A, if p ∈ a.primeFactors \ S then 1 else 0 := by simp [out]
      _ ≤ _ := by
        rw [sum_comm]
        apply sum_le_sum
        intro a _
        rw [← sum_filter]
        simp only [sum_const,smul_eq_mul,mul_one]
        exact card_le_card (fun p hp => (mem_filter.mp hp).2)
  have inner : (∑ p ∈ P, if p ∈ S then n else 0) ≤ S.card*n := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_card (fun p hp => (mem_filter.mp hp).2))
  have cost : F.card + S.card*n ≤ U.card + (S.card-1)*intervalProfileLoss S M s := by
    have h := Nat.mul_le_mul_left (S.card-1) (show n ≤ intervalProfileLoss S M s from loss)
    have u : F.card+n = U.card := Nat.add_sub_of_le fc
    have v := Nat.mul_le_mul_right n (show S.card ≤ (S.card-1)+1 by omega)
    rw [add_mul,one_mul] at v
    omega
  have l := sum_le_sum step
  rw [sum_add_distrib] at l
  refine (tau_le_deficit_cost M s bounds sub).trans ?_
  change F.card + (∑ p ∈ P, _) ≤ U.card + _ + _
  omega


/-- Actual S-smooth divisors below the truncation threshold. This avoids
coding profiles by a separate alphabet of initial primes. -/
def profileSmoothPrefix (S : Finset ℕ) (M : ℕ) : Finset ℕ :=
  (Icc 1 M).filter (fun d => d.primeFactors ⊆ S)

/-- Every minimal extension across the cutoff is a small smooth divisor
times one prime from S. The values of the primes may be arbitrarily large. -/
def profileSmoothBoundary (S : Finset ℕ) (M : ℕ) : Finset ℕ :=
  (((profileSmoothPrefix S M) ×ˢ S).image (fun z : ℕ × ℕ => z.1*z.2)).filter (fun m => M<m)

/-- The boundary certificate in Theorem 5, directly on the actual
prime factors, without a bound on the largest prime in S. -/
theorem profile_boundary_extension (S : Finset ℕ) (M v d : ℕ)
    (vp : 0<v) (smooth : v.primeFactors ⊆ S)
    (dv : d∣v) (small : d≤M) (large : M<v) :
    ∃ m ∈ profileSmoothBoundary S M, d∣m ∧ m∣v := by
  classical
  let D := v.divisors.filter (fun k => d∣k ∧ k≤M)
  have ne : D.Nonempty := ⟨d,mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨dv,vp.ne'⟩,dvd_refl _,small⟩⟩
  let k := D.max' ne
  have hk := max'_mem D ne
  obtain ⟨kv,dk,km⟩ := mem_filter.mp hk
  have kdv : k∣v := (Nat.mem_divisors.mp kv).1
  have kp : 0<k := Nat.pos_of_dvd_of_pos kdv vp
  have eq : v/k*k=v := Nat.div_mul_cancel kdv
  have qgt : 1<v/k := by
    apply lt_of_not_ge
    intro h
    have h' := Nat.mul_le_mul_right k h
    rw [eq,one_mul] at h'
    omega
  let p := (v/k).minFac
  have pp : p.Prime := Nat.minFac_prime (by omega : v/k≠1)
  have pq : p∣v/k := Nat.minFac_dvd _
  obtain ⟨r,hr⟩ := pq
  have mdv : k*p∣v := by
    refine ⟨r,?_⟩
    calc
      v = (v/k)*k := eq.symm
      _ = k*p*r := by rw [hr]; ring
  have ps : p∈S := smooth (Nat.mem_primeFactors.mpr
    ⟨pp,(dvd_mul_left p k).trans mdv,vp.ne'⟩)
  have ks : k ∈ profileSmoothPrefix S M := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨kp,km⟩,?_⟩
    intro q hq
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hq
    exact smooth (Nat.mem_primeFactors.mpr ⟨qp,qd.trans kdv,vp.ne'⟩)
  have gt : k<k*p := by
    have h := Nat.mul_le_mul_left k pp.two_le
    have hp' : 0<k := kp
    omega
  have cross : M<k*p := by
    apply lt_of_not_ge
    intro h
    have member : k*p∈D := mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨mdv,vp.ne'⟩,dk.trans (dvd_mul_right k p),h⟩
    have le := le_max' D (k*p) member
    omega
  exact ⟨k*p,mem_filter.mpr ⟨mem_image.mpr ⟨(k,p),mem_product.mpr ⟨ks,ps⟩,rfl⟩,cross⟩,
    dk.trans (dvd_mul_right k p),mdv⟩

/-- The entire boundary contains at most s times as many moduli as the
small smooth-divisor set. In particular no largest-prime factor enters
the count, even if primes in S exceed the interval length. -/
theorem profile_boundary_card (S : Finset ℕ) (M : ℕ) :
    (profileSmoothBoundary S M).card ≤ (profileSmoothPrefix S M).card*S.card := by
  classical
  unfold profileSmoothBoundary
  calc
    _ ≤ (((profileSmoothPrefix S M) ×ˢ S).image (fun z : ℕ × ℕ => z.1*z.2)).card :=
      card_filter_le _ _
    _ ≤ ((profileSmoothPrefix S M) ×ˢ S).card := card_image_le
    _ = _ := card_product _ _

end
end Erdos708
