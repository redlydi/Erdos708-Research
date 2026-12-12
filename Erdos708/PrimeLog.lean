import Erdos708.ArithmeticMoments
import Erdos708.Deficit

namespace Erdos708
open Finset Real
noncomputable section

def primeLogSum (N : ℕ) := ∑ p ∈ primesTo N, Real.log p / p

private def pot (x : ℝ) := (Real.log x + 2)/x

private theorem pot_diff (x : ℝ) (h : 2 ≤ x) :
    Real.log x / (x*(x-1)) ≤ pot (x-1) - pot x := by
  have p : 0 < x := by linarith
  have q : 0 < x-1 := by linarith
  have e := log_le_sub_one_of_pos (div_pos p q)
  rw [log_div p.ne' q.ne'] at e
  have u : (log x-log (x-1))*(x-1) ≤ 1 := by
    have r := mul_le_mul_of_nonneg_right e q.le
    rw [sub_mul (x/(x-1)),div_mul_cancel₀ _ q.ne'] at r
    linarith
  have b : log x-log (x-1) ≤ 1 := by
    by_contra neg
    have g := lt_of_not_ge neg
    nlinarith only [u,mul_lt_mul_of_pos_right g q,h]
  unfold pot
  rw [div_sub_div _ _ q.ne' p.ne',mul_comm (x-1) x]
  apply div_le_div_of_nonneg_right _ (mul_pos p q).le
  linarith

theorem prime_log_tail (N : ℕ) :
    (∑ p ∈ primesTo N, Real.log p / ((p:ℝ)*(p-1))) ≤ 2 := by
  have sub : primesTo N ⊆ Ico 2 (N+1) := fun p hp => mem_Ico.mpr
    ⟨(mem_filter.mp hp).2.two_le,mem_range.mp (mem_filter.mp hp).1⟩
  have pos (p : ℕ) (hp : p ∈ Ico 2 (N+1)) : (2:ℝ) ≤ p :=
    by exact_mod_cast (mem_Ico.mp hp).1
  have nz (p : ℕ) (hp : p ∈ Ico 2 (N+1)) (_ : p ∉ primesTo N) :
      0 ≤ Real.log p / ((p:ℝ)*(p-1)) :=
    div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by linarith [pos p hp]))
  refine (sum_le_sum_of_subset_of_nonneg sub nz).trans ?_
  rcases N.eq_zero_or_pos with rfl|np
  · simp
  let f := fun n : ℕ => -pot ((n:ℝ)-1)
  have step (p : ℕ) (hp : p ∈ Ico 2 (N+1)) :
      Real.log p / ((p:ℝ)*(p-1)) ≤ f (p+1)-f p := by
    simp only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,neg_sub_neg]
    exact pot_diff _ (pos p hp)
  refine (sum_le_sum step).trans ?_
  rw [sum_Ico_sub f (by omega)]
  have pn : 0 ≤ pot N := div_nonneg (by linarith [log_natCast_nonneg N]) (Nat.cast_nonneg _)
  have a : pot 1 = 2 := by simp [pot]
  simp only [f,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,add_sub_cancel_right]
  norm_num [a]
  linarith

private theorem log_decompose (N b : ℕ) (hb : b ∈ window 0 N) :
    Real.log b = ∑ p ∈ primesTo N, (b.factorization p:ℝ)*Real.log p := by
  have h : 0 < b ∧ b ≤ N := by simpa [window] using hb
  have sub : b.primeFactors ⊆ primesTo N := by
    intro p hp
    obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd h.1 dv).trans h.2)),pp⟩
  have eq : ∏ p ∈ primesTo N, p^b.factorization p = b := by
    have e : (∏ p ∈ b.primeFactors, p^b.factorization p) = b :=
      Nat.factorization_prod_pow_eq_self h.1.ne'
    refine Eq.trans ?_ e
    symm
    apply prod_subset sub
    intro p hp no
    have nd : ¬p ∣ b := fun dv => no (Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2,dv,h.1.ne'⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd nd]
  have cast : ∏ p ∈ primesTo N, (p:ℝ)^b.factorization p = (b:ℝ) := by exact_mod_cast eq
  have logs := Real.log_prod (primesTo N) (fun p => (p:ℝ)^b.factorization p)
    (fun p hp => pow_ne_zero _ (by exact_mod_cast (mem_filter.mp hp).2.ne_zero))
  rw [cast] at logs
  simpa only [Real.log_pow] using logs

private theorem mean_log (N : ℕ) (np : 0 < N) :
    Real.log N - 1 ≤ (∑ b ∈ window 0 N, Real.log b)/(N:ℝ) ∧
    (∑ b ∈ window 0 N, Real.log b)/(N:ℝ) ≤ Real.log N := by
  have nr : (0:ℝ) < N := by exact_mod_cast np
  have fact (n : ℕ) : ∑ b ∈ window 0 n, Real.log b = Real.log (n.factorial:ℝ) := by
    induction n with
    | zero => simp [window]
    | succ n ih =>
      have w : window 0 (n+1) = insert (n+1) (window 0 n) := by
        ext i
        simp [window]
        omega
      rw [w,sum_insert (by simp [window]),ih,Nat.factorial_succ,Nat.cast_mul,
        Real.log_mul (by positivity) (by positivity)]
  rw [fact]
  have l := Real.log_le_log (div_pos (pow_pos nr N) (by positivity))
    (Real.pow_div_factorial_le_exp N nr.le N)
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_exp] at l
  have u := Real.log_le_log (by positivity : (0:ℝ) < N.factorial)
    (by exact_mod_cast Nat.factorial_le_pow N : (N.factorial:ℝ) ≤ (N:ℝ)^N)
  rw [Real.log_pow] at u
  rw [le_div_iff₀ nr,div_le_iff₀ nr]
  constructor <;> linarith


/-- Bounded-error first Mertens estimate via the factorial, with an
explicit primorial bound on the floor error. -/
theorem prime_log_estimate (N : ℕ) (np : 0 < N) :
    log N - 3 ≤ primeLogSum N ∧ primeLogSum N ≤ log N + log 4 := by
  let V := window 0 N
  let P := primesTo N
  let v := fun (p : ℕ) => (∑ b ∈ V, (b.factorization p : ℝ))/(N:ℝ)
  have nr : (0:ℝ) < N := by exact_mod_cast np
  have prime (p : ℕ) (hp : p ∈ P) := (mem_filter.mp hp).2
  have mean : (∑ b ∈ V, log b)/(N:ℝ) = ∑ p ∈ P, v p * log p := by
    rw [sum_congr rfl (log_decompose N),sum_comm]
    simp only [v,V,P,div_eq_mul_inv,sum_mul,mul_right_comm _ (N:ℝ)⁻¹]
  have h := mean_log N np
  rw [mean] at h
  have est (p : ℕ) (hp : p ∈ P) :
      1/(p:ℝ)-1/(N:ℝ) ≤ v p ∧ v p ≤ 1/((p:ℝ)-1) := by
    have pp := prime p hp
    have bd (b : ℕ) (hb : b ∈ V) : 0 < b ∧ b ≤ N := by simpa [V,window] using hb
    have cap (b : ℕ) (hb : b ∈ V) := (Nat.factorization_lt p (bd b hb).1.ne').le.trans (bd b hb).2
    refine ⟨(canonical_multiple_density N p np pp.pos).1.trans ?_,
      (canonical_valuation_first_moment N p N np pp cap).2.trans (reciprocal_layers_le p N pp)⟩
    refine div_le_div_of_nonneg_right ?_ nr.le
    rw [countLevel,← sum_boole]
    refine sum_le_sum fun b hb => ?_
    by_cases dv : p ∣ b
    · rw [if_pos dv]
      have one : 1 ≤ b.factorization p :=
        (pp.pow_dvd_iff_le_factorization (bd b hb).1.ne').mp (by simpa)
      exact_mod_cast one
    · rw [if_neg dv]
      exact Nat.cast_nonneg _
  have hi (p : ℕ) (hp : p ∈ P) : v p * log p ≤
      log p / p + log p / ((p:ℝ)*(p-1)) := by
    refine (mul_le_mul_of_nonneg_right (est p hp).2 (log_natCast_nonneg _)).trans_eq ?_
    have pr : (1:ℝ) < p := by exact_mod_cast (prime p hp).one_lt
    have pp := sub_pos.mpr pr
    field_simp
    ring
  have lo (p : ℕ) (hp : p ∈ P) :
      log p / p ≤ v p * log p + log p / N := by
    have z := mul_le_mul_of_nonneg_right (est p hp).1 (log_natCast_nonneg p)
    simp only [div_eq_mul_inv] at z ⊢
    linarith only [z]
  have theta : (∑ p ∈ P, log p / N) ≤ log 4 := by
    have bound := primorial_le_4_pow N
    have upper : (∏ p ∈ P, (p:ℝ)) ≤ (4:ℝ)^N := by
      rw [← Nat.cast_prod]
      exact_mod_cast bound
    have pos (p : ℕ) (hp : p ∈ P) : (0:ℝ) < p := by exact_mod_cast (prime p hp).pos
    have l := log_le_log (prod_pos pos) upper
    rw [Real.log_prod _ _ (fun p hp => (pos p hp).ne'),Real.log_pow] at l
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ nr).mpr (by rw [mul_comm]; exact l)
  have a := sum_le_sum hi
  have b := sum_le_sum lo
  rw [sum_add_distrib] at a b
  unfold primeLogSum
  change log N - 3 ≤ (∑ p ∈ P, log p / p) ∧ (∑ p ∈ P, log p / p) ≤ _
  have tail := prime_log_tail N
  change (∑ p ∈ P, log p / ((p:ℝ)*(p-1))) ≤ 2 at tail
  constructor <;> linarith only [h.1,h.2,a,b,tail,theta]

end
end Erdos708
