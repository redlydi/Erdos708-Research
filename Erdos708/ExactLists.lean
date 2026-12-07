import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Fintype.Lattice
import Erdos708.Extraction
import Erdos708.Threshold

namespace Erdos708
open Finset

def exactList (s M h : ℕ) := (window s M).filter (Unitary h)

private theorem prime_prod_dvd (T : Finset ℕ) (primes : ∀ p ∈ T, p.Prime) (b : ℕ) :
    T.prod id ∣ b ↔ ∀ p ∈ T, p ∣ b := by
  constructor
  · intro h p hp
    exact (dvd_prod_of_mem id hp).trans h
  · intro all
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T fresh ih =>
      have hp := primes p (mem_insert_self ..)
      have rest p' (hi : p' ∈ T) := primes p' (mem_insert_of_mem hi)
      rw [prod_insert fresh]
      apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
      · exact Nat.coprime_prod_right_iff.mpr fun q hq =>
          (Nat.coprime_primes hp (rest q hq)).mpr (fun e => fresh (e ▸ hq))
      · exact all p (mem_insert_self ..)
      · exact ih rest (fun q hq => all q (mem_insert_of_mem hq))

/-- Inclusion-exclusion for the exact representatives of a positive label. -/
theorem exactList_inclusion_exclusion (s M h : ℕ) (pos : 0 < h) :
    ((exactList s M h).card : ℤ) =
      ∑ T ∈ h.primeFactors.powerset,
        (-1 : ℤ)^T.card * (countLevel (window s M) (h*T.prod id) : ℤ) := by
  classical
  let I := window s M
  let S := fun p => (univ : Finset {b // b ∈ I}).filter (fun b => p ∣ b.val/h)
  let f := fun (b : {b // b ∈ I}) => if h ∣ b.val then (1 : ℤ) else 0
  have indicator (P : ℕ → Prop) [DecidablePred P] :
      (((I.filter P).card : ℤ)) = ∑ b : {b // b ∈ I}, if P b.val then (1 : ℤ) else 0 := by
    calc
      _ = ∑ a ∈ I, if P a then (1 : ℤ) else 0 := (sum_boole P I).symm
      _ = _ := sum_subtype I (fun _ => Iff.rfl) (fun a => if P a then (1 : ℤ) else 0)
  have restrict (U : Finset {b // b ∈ I}) :
      ∑ b ∈ U, f b = ∑ b : {b // b ∈ I}, if b ∈ U then f b else 0 := by
    rw [← sum_filter (p := fun b => b ∈ U) (s := univ)]
    have eq : (univ : Finset {b // b ∈ I}).filter (· ∈ U) = U := by ext; simp
    rw [eq]
  have lhs : ((exactList s M h).card : ℤ) =
      ∑ b ∈ h.primeFactors.inf (fun p => (S p)ᶜ), f b := by
    rw [exactList, indicator _, restrict]
    apply sum_congr rfl
    intro b hb
    by_cases dh : h ∣ b.val
    · have equiv : b ∈ h.primeFactors.inf (fun p => (S p)ᶜ) ↔ Unitary h b.val := by
        simpa [mem_inf, S, Unitary, dh] using (unitary_profile_iff pos dh).symm
      simp [equiv, f, dh]
    · have no : ¬ Unitary h b.val := fun h => dh h.1
      simp [no, f, dh]
  have rhs (T : Finset ℕ) (ht : T ⊆ h.primeFactors) :
      ∑ b ∈ T.inf S, f b = (countLevel I (h*T.prod id) : ℤ) := by
    rw [countLevel, indicator _, restrict]
    apply sum_congr rfl
    intro b hb
    by_cases dh : h ∣ b.val
    · have cancel : h*T.prod id ∣ b.val ↔ T.prod id ∣ b.val/h := by
        conv_lhs => rw [← Nat.div_mul_cancel dh, Nat.mul_comm h (T.prod id)]
        exact Nat.mul_dvd_mul_iff_right pos
      have equiv : b ∈ T.inf S ↔ h*T.prod id ∣ b.val := by
        rw [cancel, prime_prod_dvd T (fun p hp => Nat.prime_of_mem_primeFactors (ht hp)),
          mem_inf]
        simp [S]
      simp [equiv, f, dh]
    · have no : ¬ h*T.prod id ∣ b.val := fun d => dh ((dvd_mul_right _ _).trans d)
      simp only [no, f, dh, if_false, ite_self]
  rw [lhs, inclusion_exclusion_sum_inf_compl]
  apply sum_congr rfl
  intro T ht
  rw [rhs T (mem_powerset.mp ht), zsmul_eq_mul]
  push_cast
  rfl

/-- The exact-list cardinality changes by at most 2^ω(h) between any
two windows of the same length. -/
theorem exactList_shift_error (s t M h : ℕ) (pos : 0 < h) :
    |((exactList s M h).card : ℤ) - (exactList t M h).card| ≤
      (2 : ℤ)^h.primeFactors.card := by
  rw [exactList_inclusion_exclusion s M h pos, exactList_inclusion_exclusion t M h pos,
    ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have count : (2 : ℤ)^h.primeFactors.card = ∑ _ ∈ h.primeFactors.powerset, (1 : ℤ) := by
    simp [card_powerset]
  rw [count]
  apply sum_le_sum
  intro T ht
  simp only [if_true, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  let q := h*T.prod id
  have pq : 0 < q := Nat.mul_pos pos (Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun p hp =>
    (Nat.prime_of_mem_primeFactors ((mem_powerset.mp ht) hp)).pos.ne'))
  have ⟨slo,shi⟩ := countLevel_window_error s M q pq
  have ⟨tlo,thi⟩ := countLevel_window_error t M q pq
  change |(countLevel (window s M) q : ℤ) - (countLevel (window t M) q : ℤ)| ≤ 1
  apply abs_le.mpr
  omega

/-- Uniform error in the count of exact representatives, with the
Euler product as the main term. -/
theorem exactList_euler_error (s M h : ℕ) (pos : 0 < h) :
    |((exactList s M h).card : ℝ) -
        (M : ℝ)/h * ∏ p ∈ h.primeFactors, (1 - 1/(p : ℝ))| ≤
      (2 : ℝ)^h.primeFactors.card := by
  classical
  have count := congrArg (fun x : ℤ => (x : ℝ)) (exactList_inclusion_exclusion s M h pos)
  push_cast at count
  rw [count, Finset.prod_sub (fun _ => (1 : ℝ)) (fun p : ℕ => 1/(p : ℝ)), mul_sum]
  simp only [prod_const_one, mul_one]
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have size : (2 : ℝ)^h.primeFactors.card = ∑ _ ∈ h.primeFactors.powerset, (1 : ℝ) := by
    simp [card_powerset]
  rw [size]
  apply sum_le_sum
  intro T ht
  let q := h*T.prod id
  have pq : 0 < q := Nat.mul_pos pos (Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun p hp =>
    (Nat.prime_of_mem_primeFactors ((mem_powerset.mp ht) hp)).pos.ne'))
  have main : (M : ℝ)/h * ((-1 : ℝ)^T.card * ∏ p ∈ T, (1 : ℝ)/p) =
      (-1 : ℝ)^T.card * ((M : ℝ)/q) := by
    simp only [q, Nat.cast_mul, Nat.cast_prod, id, prod_div_distrib, prod_const_one,
      div_mul_eq_div_div]
    rw [mul_left_comm, mul_one_div]
  rw [main, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have qpos : (0 : ℝ) < q := by exact_mod_cast pq
  have ⟨lo,hi⟩ := countLevel_window_error s M q pq
  have fl : (↑(M/q) : ℝ) ≤ (M : ℝ)/q :=
    (le_div_iff₀ qpos).mpr (by exact_mod_cast Nat.div_mul_le_self M q)
  have fu : (M : ℝ)/q < ↑(M/q) + 1 := by
    apply (div_lt_iff₀ qpos).mpr
    exact_mod_cast (Nat.div_lt_iff_lt_mul pq).mp (Nat.lt_succ_self (M/q))
  have lr : (↑(M/q) : ℝ) ≤ ↑(countLevel (window s M) q) := by exact_mod_cast lo
  have hr : (↑(countLevel (window s M) q) : ℝ) ≤ ↑(M/q) + 1 := by exact_mod_cast hi
  change |(countLevel (window s M) q : ℝ) - (M : ℝ)/q| ≤ 1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- If each label appears at most once per source row, the source frequency
bounds its overflow in any shifted exact list. -/
theorem exactList_overflow (A : Finset ℕ) (s M h μ : ℕ) (pos : 0 < h)
    (source : A ⊆ window 0 M) (freq : μ ≤ unitaryFrequency A h) :
    μ - (exactList s M h).card ≤ 2^h.primeFactors.card := by
  have canon : unitaryFrequency A h ≤ (exactList 0 M h).card :=
    card_le_card (filter_subset_filter _ source)
  have diff := (abs_le.mp (exactList_shift_error 0 s M h pos)).2
  let err : ℕ := 2^h.primeFactors.card
  have pow : (err : ℤ) = (2 : ℤ)^h.primeFactors.card := by
    dsimp [err]
    push_cast
    rfl
  change _ ≤ err
  rw [← pow] at diff
  have enn : (0 : ℤ) ≤ (err : ℤ) := Int.ofNat_nonneg _
  omega

/-- Count overflow only on the types that exceed capacity. This is the
finite bound used before random injections of equal labels. -/
theorem total_overflow_bound {ι : Type*} (D : Finset ι) (capacity freq : ι → ℕ)
    (minSize err n : ℕ) (sizes : ∀ i ∈ D, minSize ≤ capacity i)
    (overflow : ∀ i ∈ D, freq i - capacity i ≤ err)
    (total : (∑ i ∈ D, freq i) ≤ n) :
    minSize * (∑ i ∈ D, (freq i - capacity i)) ≤ n*err := by
  classical
  let E := D.filter (fun i => capacity i < freq i)
  have same : (∑ i ∈ D, (freq i - capacity i)) = ∑ i ∈ E, (freq i - capacity i) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro i hi
    split <;> omega
  have budget : E.card * minSize ≤ n := by
    calc
      _ = ∑ _ ∈ E, minSize := by simp
      _ ≤ ∑ i ∈ E, freq i := sum_le_sum fun i hi =>
        (sizes i (mem_filter.mp hi).1).trans (mem_filter.mp hi).2.le
      _ ≤ ∑ i ∈ D, freq i := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by simp)
      _ ≤ n := total
  have excess : (∑ i ∈ E, (freq i - capacity i)) ≤ E.card*err := by
    calc
      _ ≤ ∑ _ ∈ E, err := sum_le_sum fun i hi => overflow i (mem_filter.mp hi).1
      _ = _ := by simp
  rw [same]
  calc
    _ ≤ minSize*(E.card*err) := Nat.mul_le_mul_left _ excess
    _ = (E.card*minSize)*err := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ budget

end Erdos708
