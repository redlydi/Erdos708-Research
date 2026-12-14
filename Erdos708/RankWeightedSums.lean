import Erdos708.FewFactorsDensity
import Mathlib.NumberTheory.ArithmeticFunction

namespace Erdos708
open Finset Real
open scoped ArithmeticFunction
noncomputable section

def rankWeight (z : ℝ) (n : ℕ) : ℝ :=
  if n=0 then 0 else z^n.primeFactorsList.length

theorem rank_weight_mul (z : ℝ) (m n : ℕ) :
    rankWeight z (m*n)=rankWeight z m*rankWeight z n := by
  by_cases hm : m=0
  · simp [rankWeight,hm]
  by_cases hn : n=0
  · simp [rankWeight,hn]
  have e := (Nat.perm_primeFactorsList_mul hm hn).length_eq
  simp only [List.length_append] at e
  simp [rankWeight,hm,hn,mul_ne_zero hm hn,e,pow_add]

private def rankFn (z : ℝ) : ArithmeticFunction ℝ :=
  ⟨rankWeight z,by simp [rankWeight]⟩

private def rankHarmonicFn (z : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n=>rankWeight z n/(n:ℝ),by simp⟩

private theorem rankFn_mult (z : ℝ) : (rankFn z).IsMultiplicative := by
  refine ⟨by simp [rankFn,rankWeight],?_⟩
  intro m n _
  exact rank_weight_mul z m n

private theorem rankHarmonic_mult (z : ℝ) : (rankHarmonicFn z).IsMultiplicative := by
  refine ⟨by simp [rankHarmonicFn,rankWeight],?_⟩
  intro m n _
  change rankWeight z (m*n)/((m*n:ℕ):ℝ)=_
  rw [rank_weight_mul,Nat.cast_mul]
  exact (div_mul_div_comm _ _ _ _).symm

private theorem rankWeight_prime_pow (z : ℝ) (p j : ℕ) (pp : p.Prime) :
    rankWeight z (p^j)=z^j := by
  simp [rankWeight,pow_ne_zero j pp.ne_zero,pp.primeFactorsList_pow]

private theorem geometric_bound (x : ℝ) (xp : 0≤x) (xl : x<1) (n : ℕ) :
    (∑ j∈range n,x^j)≤(1-x)⁻¹ := by
  have identity (n : ℕ) : (∑ j∈range n,x^j)*(1-x)=1-x^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,add_mul,ih,pow_succ]
      ring
  rw [← one_div]
  apply (le_div_iff₀ (sub_pos.mpr xl)).mpr
  rw [identity]
  exact sub_le_self _ (pow_nonneg xp _)

/-- The weighted divisor sum retains the rank subtraction in the
growing-rank conflict estimate, including repeated prime factors. -/
theorem rank_weighted_divisor_bound (z : ℝ) (zp : 0≤z) (n : ℕ) (np : 0<n) :
    (∑ d∈n.divisors,rankWeight z d)≤(1+z)^n.primeFactorsList.length := by
  let F := rankFn z * (ζ : ArithmeticFunction ℝ)
  have mult : F.IsMultiplicative := (rankFn_mult z).mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have e := mult.multiplicative_factorization F np.ne'
  change F n=∏ p∈n.primeFactors,F (p^n.factorization p) at e
  have val (m : ℕ) : F m=∑ d∈m.divisors,rankWeight z d :=
    ArithmeticFunction.coe_mul_zeta_apply
  simp_rw [val] at e
  rw [e,← prime_rank_sum,← prod_pow_eq_pow_sum]
  apply prod_le_prod
  · intro p hp
    exact sum_nonneg fun d _=>by unfold rankWeight; split <;> positivity
  · intro p hp
    rw [Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp)]
    simp_rw [rankWeight_prime_pow z p _ (Nat.prime_of_mem_primeFactors hp)]
    let k := n.factorization p
    change (∑ j∈range (k+1),z^j)≤(1+z)^k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have h := pow_le_pow_left₀ zp (show z≤1+z by linarith) k
      have h' := mul_le_mul_of_nonneg_right h zp
      rw [pow_succ,pow_succ]
      nlinarith only [ih,h']

/-- Finite Euler product for the weighted harmonic sum in §3 of
growing-prime-factors. The product of p^M is used only as a finite
divisor bank, not as a bound on the integers being counted. -/
theorem rank_weighted_harmonic_euler (z : ℝ) (zp : 0<z) (zl : z<1) (M : ℕ) :
    (∑ n∈window 0 M,rankWeight z n/(n:ℝ))≤
      ∏ p∈primesTo M,(1-z/(p:ℝ))⁻¹ := by
  classical
  let P := primesTo M
  let L := ∏ p∈P,p^M
  let F := rankHarmonicFn z * (ζ : ArithmeticFunction ℝ)
  have pp (p : ℕ) (hp : p∈P) : p.Prime := (mem_filter.mp hp).2
  have lp : 0<L := prod_pos fun p hp=>pow_pos (pp p hp).pos _
  have sub : window 0 M⊆L.divisors := by
    intro n hn
    have bd : 0<n ∧ n≤M := by simpa [window] using hn
    have sup : n.primeFactors⊆P := by
      intro p hp
      obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd bd.1 dv).trans bd.2)),pr⟩
    have d : n∣L := by
      rw [← Nat.factorization_prod_pow_eq_self bd.1.ne']
      apply dvd_trans (prod_dvd_prod_of_subset n.primeFactors P (fun p=>p^n.factorization p) sup)
      exact prod_dvd_prod_of_dvd _ _ (fun p hp=>pow_dvd_pow _ ((Nat.factorization_lt p bd.1.ne').le.trans bd.2))
    exact Nat.mem_divisors.mpr ⟨d,lp.ne'⟩
  have mult : F.IsMultiplicative := (rankHarmonic_mult z).mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have pair : (↑P : Set ℕ).Pairwise (fun p q=>Nat.Coprime (p^M) (q^M)) := by
    intro p hp q hq ne
    exact ((Nat.coprime_primes (pp p hp) (pp q hq)).mpr ne).pow _ _
  have e := mult.map_prod (fun p=>p^M) P pair
  have val (m : ℕ) : F m=∑ d∈m.divisors,rankWeight z d/(d:ℝ) :=
    ArithmeticFunction.coe_mul_zeta_apply
  change F L=∏ p∈P,F (p^M) at e
  simp_rw [val] at e
  calc
    _ ≤ ∑ n∈L.divisors,rankWeight z n/(n:ℝ) := sum_le_sum_of_subset_of_nonneg sub
      (fun n _ _=>div_nonneg (by unfold rankWeight; split <;> positivity) (Nat.cast_nonneg _))
    _ = _ := e
    _ ≤ _ := by
      apply prod_le_prod
      · intro p hp
        exact sum_nonneg fun n _=>div_nonneg (by unfold rankWeight; split <;> positivity) (Nat.cast_nonneg _)
      · intro p hp
        rw [Nat.sum_divisors_prime_pow (pp p hp)]
        simp_rw [rankWeight_prime_pow z p _ (pp p hp),Nat.cast_pow,← div_pow]
        exact geometric_bound _ (by positivity)
          ((div_lt_one (by exact_mod_cast (pp p hp).pos)).mpr
            (zl.trans_le (by exact_mod_cast (pp p hp).one_le))) _

end
end Erdos708
