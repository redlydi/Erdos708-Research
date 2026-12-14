import Erdos708.RareRepeatPlacement
import Erdos708.ArithmeticMoments
import Erdos708.DivisorGrowth

namespace Erdos708
open Finset

private theorem pair_divisor_card (p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    (p*q).divisors.card ≤ 4 := by
  rw [Nat.card_divisors (mul_ne_zero hp.ne_zero hq.ne_zero),
    Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors,hq.primeFactors,
    Nat.factorization_mul hp.ne_zero hq.ne_zero]
  by_cases e : p=q
  · subst q
    simp [hp.factorization,Finsupp.single_apply]
  · rw [show ({p} : Finset ℕ) ∪ {q} = {p,q} by ext k; simp]
    simp [hp.factorization,hq.factorization,Finsupp.single_apply,e,Ne.symm e]

set_option maxHeartbeats 2500000 in
/-- Theorem C. An alternative proof through the checked rare-repeat
placement theorem. The actual pair multiplicities and prime counts
are derived from the distinct source integers, not assumed. Repeated
primes are even allowed. The estimate is uniform in the window shift. -/
theorem tau_le_four_prime_same_scale (C : ℕ) (cpos : 1≤C) :
    ∃ N : ℕ, ∀ (A P : Finset ℕ) (X M s : ℕ),
      N≤X → M∈A → (∀ a∈A,a≤M) →
      (∀ p∈P,p.Prime ∧ X≤p ∧ p≤C*X) →
      (∀ a∈A,∃ p∈P,∃ q∈P,∃ r∈P,∃ t∈P,a=(p*q)*(r*t)) →
      tau A (window s M) ≤ 2*A.card-1 := by
  classical
  let T : ℝ := 50000*(C:ℝ)^4+1
  obtain ⟨N₀,hN₀⟩ := exists_nat_ge (Real.exp T)
  let N := max (max C (C^4)) (max 4 N₀)
  refine ⟨N,?_⟩
  intro A P X M s hn hM upper primes factors
  have xc : C≤X := ((le_max_left C (C^4)).trans (le_max_left _ _)).trans hn
  have xc4 : C^4≤X := ((le_max_right C (C^4)).trans (le_max_left _ _)).trans hn
  have x4 : 4≤X := ((le_max_left 4 N₀).trans (le_max_right _ _)).trans hn
  have nx : N₀≤X := ((le_max_right 4 N₀).trans (le_max_right _ _)).trans hn
  let Y := C*X
  let L := Real.log (X:ℝ)
  have cp : (0:ℝ)<C := by exact_mod_cast (show 0<C by omega)
  have xp : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have yp : (0:ℝ)<Y := by dsimp [Y]; positivity
  have TL : T≤L := by
    have z := Real.log_le_log (Real.exp_pos T)
      (hN₀.trans (show (N₀:ℝ)≤X by exact_mod_cast nx))
    rwa [Real.log_exp] at z
  have L1 : 1≤L := by dsimp [T] at TL; linarith only [TL, pow_nonneg cp.le 4]
  have Lp : 0<L := by linarith
  let Pair := fun h : ℕ => ∃ p∈P,∃ q∈P,h=p*q
  have chooseSplit (a : ℕ) : ∃ u v : ℕ, a∈A→a=u*v ∧ Pair u ∧ Pair v := by
    by_cases ha : a∈A
    · obtain ⟨p,hp,q,hq,r,hr,t,ht,e⟩ := factors a ha
      exact ⟨p*q,r*t,fun _=>⟨e,⟨p,hp,q,hq,rfl⟩,⟨r,hr,t,ht,rfl⟩⟩⟩
    · exact ⟨1,1,fun h=>(ha h).elim⟩
  choose u v hs using chooseSplit
  have split (a : ℕ) (ha : a∈A) : a=u a*v a := (hs a ha).1
  have pairBounds (h : ℕ) (hh : Pair h) : X^2≤h ∧ h≤Y^2 := by
    obtain ⟨p,hp,q,hq,rfl⟩ := hh
    exact ⟨by simpa [pow_two] using Nat.mul_le_mul (primes p hp).2.1 (primes q hq).2.1,
      by simpa [Y,pow_two] using Nat.mul_le_mul (primes p hp).2.2 (primes q hq).2.2⟩
  have ab (a : ℕ) (ha : a∈A) : X^4≤a ∧ a≤Y^4 := by
    have U := pairBounds (u a) (hs a ha).2.1
    have V := pairBounds (v a) (hs a ha).2.2
    rw [split a ha]
    exact ⟨by simpa [← pow_add] using Nat.mul_le_mul U.1 V.1,
      by simpa [← pow_add] using Nat.mul_le_mul U.2 V.2⟩
  have m64 : 64≤M := by
    exact (show 64≤4^4 by decide).trans ((Nat.pow_le_pow_left x4 4).trans (ab M hM).1)
  have mp : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have bounds (a : ℕ) (ha : a∈A) : 2≤a ∧ a≤M :=
    ⟨(show 2≤4^4 by decide).trans ((Nat.pow_le_pow_left x4 4).trans (ab a ha).1),upper a ha⟩
  have pairOf (i : ℕ×Bool) (hi : i.1∈A) : Pair (splitLabel u v i) := by
    cases e : i.2
    · simpa [splitLabel,e] using (hs i.1 hi).2.2
    · simpa [splitLabel,e] using (hs i.1 hi).2.1
  have otherOf (i : ℕ×Bool) (hi : i.1∈A) : Pair (splitLabel v u i) := by
    cases e : i.2
    · simpa [splitLabel,e] using (hs i.1 hi).2.1
    · simpa [splitLabel,e] using (hs i.1 hi).2.2
  have pairProd (i : ℕ×Bool) (hi : i.1∈A) :
      i.1=splitLabel u v i*splitLabel v u i := by
    cases e : i.2 <;> simpa [splitLabel,e,mul_comm] using split i.1 hi
  let B := (P×ˢP).image (fun e=>e.1*e.2)
  have memB (h : ℕ) (hh : Pair h) : h∈B := by
    obtain ⟨p,hp,q,hq,rfl⟩ := hh
    exact mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,rfl⟩
  have bc : B.card≤P.card^2 := by
    calc
      _ ≤ (P×ˢP).card := card_image_le
      _ = _ := by simp [pow_two]
  let K : ℝ := 2*(Y:ℝ)^2*(P.card:ℝ)^2
  have kn : 0≤K := by dsimp [K]; positivity
  have primeCount : (P.card:ℝ)*L≤3*(Y:ℝ) := by
    have h := large_prime_count_log_le P X Y (by omega)
      (fun p hp=>(primes p hp).1) (fun p hp=>(primes p hp).2)
    have log4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
    exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_left (show Real.log 4≤3 by linarith only [log4]) yp.le])
  have square := pow_le_pow_left₀ (show 0≤(P.card:ℝ)*L by positivity) primeCount 2
  have KL : K*L^2≤18*(C:ℝ)^4*M := by
    calc
      _ = (2*(Y:ℝ)^2)*((P.card:ℝ)*L)^2 := by dsimp [K]; ring
      _ ≤ (2*(Y:ℝ)^2)*(3*(Y:ℝ))^2 := mul_le_mul_of_nonneg_left square (by positivity)
      _ = 18*(C:ℝ)^4*(X:ℝ)^4 := by simp only [Y,Nat.cast_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast (ab M hM).1) (by positivity)
  have logY : Real.log (Y:ℝ) = Real.log (C:ℝ)+L := by
    simp only [Y,Nat.cast_mul,L,Real.log_mul cp.ne' xp.ne']
  have logC : Real.log (C:ℝ)≤L := Real.log_le_log cp (by exact_mod_cast xc)
  have logM : Real.log (M:ℝ)≤4*Real.log (Y:ℝ) := by
    have q := Real.log_le_log mp (show (M:ℝ)≤(Y:ℝ)^4 by exact_mod_cast (ab M hM).2)
    rw [Real.log_pow] at q
    norm_num at q
    exact q
  have logb : 1+Real.log (M:ℝ)≤9*L := by linarith only [logY,logC,logM,L1]
  have logn : 0≤Real.log (M:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤M by omega))
  have target : K*4*(1+Real.log (M:ℝ))≤(M:ℝ)/64 := by
    have mulbound : (64*(K*4*(9*L)))*L≤(M:ℝ)*L := by
      calc
        _ = 2304*(K*L^2) := by ring
        _ ≤ 2304*(18*(C:ℝ)^4*M) := mul_le_mul_of_nonneg_left KL (by norm_num)
        _ ≤ _ := by
          have h : 41472*(C:ℝ)^4≤L := by
            dsimp [T] at TL
            linarith only [TL,pow_nonneg cp.le 4]
          have hh := mul_le_mul_of_nonneg_right h mp.le
          nlinarith only [hh]
    have b : 64*(K*4*(9*L))≤(M:ℝ) := by
      by_contra! bad
      exact (not_lt_of_ge mulbound) (mul_lt_mul_of_pos_right bad Lp)
    have h := mul_le_mul_of_nonneg_left logb (by positivity : 0≤K*4)
    linarith only [b,h]
  apply tau_le_rare_repeat_split A s M M u v K hM m64 kn bounds split
  · intro a ha h hh p hp hd
    have ph : Pair h := by
      rcases (show h=u a ∨ h=v a by simpa using hh) with e|e
      · simpa [e] using (hs a ha).2.1
      · simpa [e] using (hs a ha).2.2
    have hy := (pairBounds h ph).2
    obtain ⟨r,hr,t,ht,e⟩ := ph
    have px : X≤p := by
      rw [e] at hd
      rcases hp.dvd_mul.mp hd with h|h
      · rw [(Nat.prime_dvd_prime_iff_eq hp (primes r hr).1).mp h]
        exact (primes r hr).2.1
      · rw [(Nat.prime_dvd_prime_iff_eq hp (primes t ht).1).mp h]
        exact (primes t ht).2.1
    calc
      _ ≤ Y^4 := by simpa [← pow_mul] using Nat.pow_le_pow_left hy 2
      _ = C^4*X^4 := by simp [Y,mul_pow]
      _ ≤ p*a := Nat.mul_le_mul (xc4.trans px) (ab a ha).1
      _ = _ := Nat.mul_comm _ _
  · intro h
    let D := (compositeOccurrences A M u v).filter (fun i=>splitLabel u v i=h)
    have inside (i : ℕ×Bool) (hi : i∈D) : i.1∈A :=
      mem_of_mem_erase (mem_product.mp (mem_filter.mp (mem_filter.mp hi).1).1).1
    have lab (i : ℕ×Bool) (hi : i∈D) : splitLabel u v i=h := (mem_filter.mp hi).2
    have dc : D.card≤2*P.card^2 := by
      calc
        _ ≤ (B×ˢ(univ : Finset Bool)).card := by
          apply card_le_card_of_injOn (fun i=> (splitLabel v u i,i.2))
          · intro i hi
            exact mem_product.mpr ⟨memB _ (otherOf i (inside i hi)),mem_univ _⟩
          · intro i hi j hj eq
            have e1 : splitLabel v u i=splitLabel v u j := congrArg Prod.fst eq
            have sndEq := congrArg Prod.snd eq
            have e2 : i.2=j.2 := sndEq
            apply Prod.ext
            · rw [pairProd i (inside i hi),pairProd j (inside j hj),lab i hi,lab j hj,e1]
            · exact e2
        _ = B.card*2 := by simp
        _ ≤ _ := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right 2 bc
    by_cases nonempty : D.Nonempty
    · obtain ⟨i,hi⟩ := nonempty
      have hy : h≤Y^2 := by rw [← lab i hi]; exact (pairBounds _ (pairOf i (inside i hi))).2
      change (h:ℝ)*D.card≤K
      calc
        _ ≤ (Y:ℝ)^2*(2*(P.card:ℝ)^2) := mul_le_mul (by exact_mod_cast hy)
          (by exact_mod_cast dc) (Nat.cast_nonneg _) (by positivity)
        _ = _ := by dsimp [K]; ring
    · have e : D=∅ := not_nonempty_iff_eq_empty.mp nonempty
      change (h:ℝ)*D.card≤K
      simpa [e] using kn
  · intro i hi
    have ha : i.1∈A := mem_of_mem_erase (mem_product.mp (mem_filter.mp hi).1).1
    obtain ⟨p,hp,q,hq,e⟩ := pairOf i ha
    have d : ((splitLabel u v i).divisors.card:ℝ)≤4 := by
      rw [e]
      exact_mod_cast pair_divisor_card p q (primes p hp).1 (primes q hq).1
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d kn) (by linarith only [logn])).trans target

end Erdos708
