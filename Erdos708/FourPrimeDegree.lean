import Erdos708.FourPrimeExpansion
import Erdos708.FourPrimeCores
import Erdos708.CoreHall

namespace Erdos708
open Finset

private theorem core_scale (M d t : ℕ) (big : 256 ≤ M) (pos : 0 < d)
    (dt : d ≤ t*t) (tm : t*d ≤ M) :
    4 ≤ M/d ∧ Real.log (M:ℝ) ≤ 4*Real.log ((M/d:ℕ):ℝ) := by
  let L := M/d
  have tl : t ≤ L := (Nat.le_div_iff_mul_le pos).mpr tm
  have dl := dt.trans (Nat.mul_le_mul tl tl)
  have upper : M < (L+1)*(L*L) :=
    ((Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self L)).trans_le
      (Nat.mul_le_mul_left _ dl)
  have four : 4 ≤ L := by
    by_contra! h
    have le : L ≤ 3 := by omega
    have b := upper.trans_le (Nat.mul_le_mul (Nat.add_le_add_right le 1) (Nat.mul_le_mul le le))
    omega
  have ml : M ≤ L^4 := by
    calc
      M ≤ (L+1)*(L*L) := upper.le
      _ ≤ (L*L)*(L*L) := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring
  have m0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have h := Real.log_le_log m0 (show (M:ℝ) ≤ (L:ℝ)^4 by exact_mod_cast ml)
  rw [Real.log_pow] at h
  norm_num at h
  exact ⟨four,h⟩

set_option maxHeartbeats 3500000 in
private theorem core_expansion {ι : Type*} (T : Finset ι) (s M d b K : ℕ)
    (p t : ι → ℕ) (big : 256 ≤ M) (pos : 0 < d)
    (prime : ∀ i ∈ T, (p i).Prime ∧ (t i).Prime)
    (order : ∀ i ∈ T, p i ≤ t i ∧ d ≤ t i*t i)
    (upper : ∀ i ∈ T, (p i*t i)*d ≤ M)
    (inj : Set.InjOn (fun i => (p i,t i)) T)
    (budget : 192*(6+2*Real.log 4)*((K+1:ℕ):ℝ)*
      (1+∑ q ∈ primesTo M, 1/(q:ℝ)) ≤ Real.log M) :
    K*T.card ≤ (T.biUnion (fun i => ((window s M).filter (p i*d ∣ ·)).erase b)).card := by
  classical
  by_cases hn : T.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨a,ha⟩ := hn
  let L := M/d
  let U := T.image (fun i => (p i,t i))
  have scale := core_scale M d (t a) big pos (order a ha).2
    ((Nat.mul_le_mul_right d (Nat.le_mul_of_pos_left (t a) (prime a ha).1.pos)).trans (upper a ha))
  have data (z : ℕ×ℕ) (hz : z ∈ U) :
      z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.1*z.2 ≤ L := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact ⟨(prime i hi).1,(prime i hi).2,(order i hi).1,
      (Nat.le_div_iff_mul_le pos).mpr (upper i hi)⟩
  have sub : U.image Prod.fst ⊆ primesTo M := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hq
    obtain ⟨pr,pt,_,h⟩ := data z hz
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_mul_of_pos_right z.1 pt.pos).trans (h.trans (Nat.div_le_self M d)))),pr⟩
  have mass := sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => 1/(q:ℝ)) sub
    (fun _ _ _ => by positivity)
  have bp : 0 ≤ 6+2*Real.log 4 := by
    linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  have h := semiprime_window_expansion U (s/d) L (K+1) scale.1
    (fun z hz => ⟨(data z hz).1,(data z hz).2.1⟩)
    (fun z hz => (data z hz).2.2.1) (fun z hz => (data z hz).2.2.2) (by
      have m := mul_le_mul_of_nonneg_left (add_le_add_right mass 1)
        (show 0 ≤ 192*(6+2*Real.log 4)*((K+1:ℕ):ℝ) by positivity)
      dsimp [L]
      linarith only [m,budget,scale.2])
  rw [show U.card = T.card from card_image_of_injOn inj] at h
  let B := T.biUnion (fun i => ((window s M).filter (p i*d ∣ ·)).erase b)
  have bound : (K+1)*T.card ≤ (insert b B).card := by
    refine h.trans ?_
    apply card_le_card_of_injOn (fun x => x*d)
    · intro x hx
      obtain ⟨z,hz,hx⟩ := mem_biUnion.mp hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      obtain ⟨hw,dv⟩ := mem_filter.mp hx
      obtain ⟨lo,up⟩ := mem_Ioc.mp hw
      by_cases e : x*d = b
      · exact mem_insert.mpr (Or.inl e)
      apply mem_insert_of_mem
      refine mem_biUnion.mpr ⟨i,hi,mem_erase.mpr ⟨e,mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨(Nat.div_lt_iff_lt_mul pos).mp lo,?_⟩,mul_dvd_mul_right dv d⟩⟩⟩
      refine (Nat.mul_le_mul_right d up).trans ?_
      rw [add_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self s d) (Nat.div_mul_le_self M d)
    · intro x _ y _ e
      exact Nat.eq_of_mul_eq_mul_right pos e
  have le := bound.trans (card_insert_le b B)
  have cp := card_pos.mpr (show T.Nonempty from ⟨a,ha⟩)
  rw [add_mul,one_mul] at le
  change K*T.card ≤ B.card
  omega

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 4000 in
/-- Theorem A. D bounds the closed neighbourhood of each distinct core,
so the graph of maximum degree Δ admits D = Δ + 1. -/
theorem tau_le_four_prime_degree :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (A : Finset ℕ) (M s D : ℕ) (p q r t : ℕ → ℕ),
      N ≤ M → M ∈ A → (∀ a ∈ A, a ≤ M) →
      (∀ a ∈ A, a = (p a*(q a*r a))*t a) →
      (∀ a ∈ A, (p a).Prime ∧ (q a).Prime ∧ (r a).Prime ∧ (t a).Prime) →
      (∀ a ∈ A, p a < q a ∧ q a < r a ∧ r a < t a) →
      (∀ a ∈ A, ((A.image (fun b => q b*r b)).filter
        (fun d => 1 < (q a*r a).gcd d)).card ≤ D) →
      (D:ℝ) ≤ c * Real.log M / Real.log (Real.log M) →
      tau A (window s M) ≤ 2*A.card-1 := by
  classical
  let B := 6+2*Real.log 4
  let C := 2+Real.log 4/Real.log 2-Real.log (Real.log 2)
  have bp : 0 < B := by
    dsimp [B]
    linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  obtain ⟨n,hn⟩ := exists_nat_ge (Real.exp (Real.exp (max 1 C)))
  refine ⟨1/(3456*B),by positivity,max 256 n,?_⟩
  intro A M s D p q r t big hM upper factors primes order degree small
  have m256 : 256 ≤ M := (le_max_left _ _).trans big
  have mp : 0 < M := by omega
  let core := fun a => q a*r a
  have cp (a : ℕ) (ha : a ∈ A) : 1 < core a := by
    have h := primes a ha
    exact h.2.1.one_lt.trans_le (Nat.le_mul_of_pos_right _ h.2.2.1.pos)
  have dp : 1 ≤ D := by
    apply le_trans _ (degree M hM)
    apply card_pos.mpr
    exact ⟨core M,mem_filter.mpr ⟨mem_image_of_mem core hM,by
      change 1 < (core M).gcd (core M)
      simpa using cp M hM⟩⟩
  let K := 8*D
  have ll : max 1 C ≤ Real.log (Real.log M) := by
    have h := Real.log_le_log (Real.exp_pos _) (hn.trans
      (show (n:ℝ) ≤ M by exact_mod_cast (le_max_right _ _).trans big))
    rw [Real.log_exp] at h
    have h' := Real.log_le_log (Real.exp_pos _) h
    rwa [Real.log_exp] at h'
  have llp : 0 < Real.log (Real.log M) := lt_of_lt_of_le zero_lt_one
    ((le_max_left _ _).trans ll)
  have budget : 192*B*((K+1:ℕ):ℝ)*(1+∑ z ∈ primesTo M, 1/(z:ℝ)) ≤ Real.log M := by
    have mass : 1+(∑ z ∈ primesTo M, 1/(z:ℝ)) ≤ 2*Real.log (Real.log M) := by
      have h := (le_max_right 1 C).trans ll
      dsimp [C] at h
      linarith only [h,prime_reciprocal_loglog_upper M (by omega)]
    have dk : ((K+1:ℕ):ℝ) ≤ 9*D := by
      exact_mod_cast (show K+1 ≤ 9*D by dsimp [K]; omega)
    have sm := (le_div_iff₀ llp).mp small
    rw [one_div,inv_mul_eq_div] at sm
    have fin := (le_div_iff₀ (by positivity)).mp sm
    have u := mul_le_mul_of_nonneg_left mass (show 0 ≤ 192*B*((K+1:ℕ):ℝ) by positivity)
    have v := mul_le_mul_of_nonneg_left dk (show 0 ≤ 384*B*Real.log (Real.log M) by positivity)
    refine u.trans (le_trans ?_ fin)
    convert v using 1 <;> ring
  have bounds (a : ℕ) (ha : a ∈ A) : 0 < a ∧ a ≤ M := by
    refine ⟨?_,upper a ha⟩
    rw [factors a ha]
    obtain ⟨hp,hq,hr,ht⟩ := primes a ha
    exact Nat.mul_pos (Nat.mul_pos hp.pos (Nat.mul_pos hq.pos hr.pos)) ht.pos
  have reserve := interval_multiple_capacity s M M 1 mp (by simp)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((window s M).filter (M ∣ ·)).card from reserve)
  let S := A.erase M
  let d := fun i : S => core i.val
  let W := fun i : S => ((window s M).filter (p i.val*d i ∣ ·)).erase b
  have inside (i : S) : i.val ∈ A := mem_of_mem_erase i.property
  have deg (i : S) : 8*((univ.image d).filter (fun e => 1 < (d i).gcd e)).card ≤ K := by
    apply Nat.mul_le_mul_left
    refine le_trans (card_le_card ?_) (degree i.val (inside i))
    intro e he
    obtain ⟨hh,gt⟩ := mem_filter.mp he
    obtain ⟨j,_,rfl⟩ := mem_image.mp hh
    exact mem_filter.mpr ⟨mem_image_of_mem core (inside j),gt⟩
  have expansion (T : Finset S) (c : ℕ) (same : ∀ i ∈ T, d i = c) :
      K*T.card ≤ (T.biUnion W).card := by
    by_cases hnT : T.Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp hnT]
    obtain ⟨j,hj⟩ := hnT
    have cpos : 0 < c := by rw [← same j hj]; exact lt_trans zero_lt_one (cp _ (inside j))
    have eq (i : S) (hi : i ∈ T) : i.val = p i.val*t i.val*c := by
      rw [← same i hi]
      exact (factors _ (inside i)).trans (by dsimp [d,core]; ring)
    have h := core_expansion T s M c b K (fun i => p i.val) (fun i => t i.val)
      m256 cpos (fun i _ => ⟨(primes _ (inside i)).1,(primes _ (inside i)).2.2.2⟩)
      (by
        intro i hi
        obtain ⟨u,v,w⟩ := order _ (inside i)
        rw [← same i hi]
        exact ⟨(u.trans (v.trans w)).le,Nat.mul_le_mul (v.trans w).le w.le⟩)
      (fun i hi => (eq i hi).symm.le.trans (upper _ (inside i))) (by
        intro i hi j hj e
        apply Subtype.ext
        exact (eq i hi).trans ((congrArg (fun z : ℕ×ℕ => z.1*z.2*c) e).trans (eq j hj).symm))
      budget
    refine h.trans (card_le_card ?_)
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨i,hi,by simpa only [W,same i hi] using hx⟩
  obtain ⟨a,place,free⟩ := core_hall_placement d W K (by dsimp [K]; omega)
    (fun i => lt_trans zero_lt_one (cp _ (inside i))) deg expansion
  let point := fun x => if hx : x ∈ S then a ⟨x,hx⟩ else 0
  apply tau_le_four_prime_core_assignment A s M M b p q r t point hM bounds factors primes order
    (mem_filter.mp hb).1 (mem_filter.mp hb).2
  · intro x hx
    have h := mem_erase.mp (place ⟨x,hx⟩)
    rw [show point x = a ⟨x,hx⟩ by simp [point,show x ∈ S from hx]]
    exact ⟨(mem_filter.mp h.2).1,h.1,(mem_filter.mp h.2).2⟩
  · intro x hx y hy ne e
    apply free ⟨x,hx⟩ ⟨y,hy⟩ (fun h => ne (congrArg Subtype.val h))
    simpa only [point,dif_pos (show x ∈ S from hx),dif_pos (show y ∈ S from hy)] using e

end Erdos708
