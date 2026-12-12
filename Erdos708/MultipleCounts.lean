import Erdos708.Placement

namespace Erdos708
open Finset

/-- Exact shifted multiple count, uniform in the shift and modulus. -/
theorem countLevel_window (s M q : ℕ) (pos : 0 < q) :
    countLevel (window s M) q = (s+M)/q - s/q := by
  let J := Ioc (s/q) ((s+M)/q)
  have card : J.card = (s+M)/q - s/q := by simp [J]
  rw [← card]
  symm
  apply card_bij (fun i _ => i*q)
  · intro i hi
    have hi' := mem_Ioc.mp hi
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,dvd_mul_left _ _⟩
    · exact (Nat.div_lt_iff_lt_mul pos).mp hi'.1
    · exact (Nat.le_div_iff_mul_le pos).mp hi'.2
  · intro i _ j _ eq
    exact Nat.eq_of_mul_eq_mul_right pos eq
  · intro b hb
    obtain ⟨hI,dvd⟩ := mem_filter.mp hb
    obtain ⟨lo,up⟩ := mem_Ioc.mp hI
    have div := Nat.div_mul_cancel dvd
    refine ⟨b/q, mem_Ioc.mpr ⟨?_,?_⟩,div⟩
    · apply (Nat.div_lt_iff_lt_mul pos).mpr
      rwa [div]
    · apply (Nat.le_div_iff_mul_le pos).mpr
      rwa [div]

/-- Every distinct positive cofactor in a group is at most Q. Summing
over divisors of z bounds the total gcd by d(z) Q. -/
theorem cofactor_gcd_sum (z Q : ℕ) (pos : 0 < z) (S : Finset ℕ)
    (bound : S ⊆ window 0 Q) :
    (∑ m ∈ S, z.gcd m) ≤ ((window 0 z).filter (· ∣ z)).card * Q := by
  let D := (window 0 z).filter (· ∣ z)
  have point (m : ℕ) : z.gcd m ≤ ∑ t ∈ D, if t ∣ m then t else 0 := by
    have member : z.gcd m ∈ D := by
      have gpos := Nat.gcd_pos_of_pos_left m pos
      have gdz := Nat.gcd_dvd_left z m
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨gpos, by simpa using Nat.le_of_dvd pos gdz⟩,gdz⟩
    simpa [Nat.gcd_dvd_right] using
      (single_le_sum (f := fun t => if t ∣ m then t else 0) (fun _ _ => Nat.zero_le _) member)
  calc
    _ ≤ ∑ m ∈ S, ∑ t ∈ D, if t ∣ m then t else 0 := sum_le_sum fun m _ => point m
    _ = ∑ t ∈ D, (S.filter (t ∣ ·)).card * t := by
      rw [sum_comm]
      apply sum_congr rfl
      intro t ht
      rw [← sum_filter]
      simp
    _ ≤ ∑ _ ∈ D, Q := by
      apply sum_le_sum
      intro t ht
      have tp := (mem_Ioc.mp (mem_filter.mp ht).1).1
      have sub := card_le_card (filter_subset_filter (t ∣ ·) bound)
      change _ ≤ countLevel (window 0 Q) t at sub
      rw [countLevel_window 0 Q t tp] at sub
      simp only [Nat.zero_add,Nat.zero_div,Nat.sub_zero] at sub
      exact (Nat.mul_le_mul_right t sub).trans (Nat.div_mul_le_self Q t)
    _ = D.card * Q := by simp

/-- Shifting a window of fixed length changes the multiple count by at most
one from its count on the canonical window. -/
theorem countLevel_window_error (s M q : ℕ) (pos : 0 < q) :
    M/q ≤ countLevel (window s M) q ∧ countLevel (window s M) q ≤ M/q+1 := by
  refine ⟨interval_multiple_capacity s M q (M/q) pos (Nat.div_mul_le_self M q), ?_⟩
  rw [countLevel_window s M q pos]
  have rem : s%q + M%q < 2*q := by
    have := Nat.mod_lt s pos
    have := Nat.mod_lt M pos
    omega
  have eq : s+M = (s%q + M%q) + (s/q+M/q)*q := by
    rw [Nat.add_mul]
    have ds := Nat.mod_add_div' s q
    have dm := Nat.mod_add_div' M q
    omega
  rw [eq,Nat.add_mul_div_right _ _ pos]
  have lt : (s%q+M%q)/q < 2 := (Nat.div_lt_iff_lt_mul pos).mpr rem
  have upper : (s%q+M%q)/q + (s/q+M/q) ≤ s/q + (M/q+1) := by
    exact (Nat.add_le_add_right (show (s%q+M%q)/q ≤ 1 by omega) _).trans_eq (by ac_rfl)
  exact Nat.sub_le_iff_le_add.mpr (upper.trans_eq (Nat.add_comm _ _))

/-- Uniform collision-count bound for two divisibility requirements. -/
theorem count_common_multiples (s M h k : ℕ) (posh : 0 < h) (posk : 0 < k) :
    ((window s M).filter (fun b => h ∣ b ∧ k ∣ b)).card ≤ M/(h.lcm k)+1 := by
  simpa only [countLevel, Nat.lcm_dvd_iff] using
    (countLevel_window_error s M (h.lcm k) (Nat.pos_of_ne_zero
      (Nat.lcm_ne_zero posh.ne' posk.ne'))).2

/-- Two incompatible unitary requirements have no shared representative. -/
theorem incompatible_unitary_requirements {h k b p : ℕ}
    (ph : p ∈ h.primeFactors) (pk : p ∈ k.primeFactors)
    (diff : h.factorization p ≠ k.factorization p)
    (dh : h ∣ b) (dk : k ∣ b) :
    ¬ (h.Coprime (b/h) ∧ k.Coprime (b/k)) := by
  rintro ⟨ch,ck⟩
  have eh := Nat.factorization_eq_of_coprime_left ch
    (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp ph)
  have ek := Nat.factorization_eq_of_coprime_left ck
    (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp pk)
  rw [Nat.mul_comm, Nat.div_mul_cancel dh] at eh
  rw [Nat.mul_comm, Nat.div_mul_cancel dk] at ek
  exact diff (eh.symm.trans ek)

/-- Exact unitary lists are the multiples of h after excluding the
multiples of hp for each distinct prime divisor p of h. -/
theorem unitary_profile_iff {h b : ℕ} (pos : 0 < h) (div : h ∣ b) :
    h.Coprime (b/h) ↔ ∀ p ∈ h.primeFactors, ¬ h*p ∣ b := by
  classical
  have cancel (p : ℕ) : h*p ∣ b ↔ p ∣ b/h := by
    conv_lhs => rw [← Nat.div_mul_cancel div, Nat.mul_comm h p]
    exact Nat.mul_dvd_mul_iff_right pos
  constructor
  · intro cop p hp bad
    exact (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
      (cop.of_dvd_left (Nat.dvd_of_mem_primeFactors hp)) ((cancel p).mp bad)
  · intro clean
    by_contra no
    obtain ⟨p,hp,ph,pq⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
    exact clean p (Nat.mem_primeFactors.mpr ⟨hp,ph,pos.ne'⟩) ((cancel p).mpr pq)

/-- Summing the additional-label gcd estimate over extracted groups.
The frequency condition W ≤ d |G_d| and the total size bound account
for all groups, even if numerical cofactors recur across groups. -/
theorem extracted_cofactor_gcd_sum (z M W n : ℕ) (posz : 0 < z)
    (D : Finset ℕ) (C : ℕ → Finset ℕ)
    (bound : ∀ d ∈ D, C d ⊆ window 0 (M/d))
    (heavy : ∀ d ∈ D, W ≤ d * (C d).card)
    (total : (∑ d ∈ D, (C d).card) ≤ n) :
    W * (∑ d ∈ D, ∑ m ∈ C d, z.gcd m) ≤
      ((window 0 z).filter (· ∣ z)).card * (M*n) := by
  let e := ((window 0 z).filter (· ∣ z)).card
  calc
    _ = ∑ d ∈ D, W * ∑ m ∈ C d, z.gcd m := mul_sum ..
    _ ≤ ∑ d ∈ D, e * (M*(C d).card) := by
      apply sum_le_sum
      intro d hd
      have gcd := cofactor_gcd_sum z (M/d) posz (C d) (bound d hd)
      calc W * (∑ m ∈ C d, z.gcd m) ≤ W * (e*(M/d)) := Nat.mul_le_mul_left _ gcd
           _ = e * ((M/d)*W) := by ac_rfl
           _ ≤ e * ((M/d)*(d*(C d).card)) :=
             Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (heavy d hd))
           _ = e * ((M/d*d)*(C d).card) := by rw [Nat.mul_assoc]
           _ ≤ e * (M*(C d).card) :=
             Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.div_mul_le_self M d))
    _ = e * (M * ∑ d ∈ D, (C d).card) := by simp only [mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ total)

end Erdos708
