import Erdos708.ValuationMoments
import Mathlib.Data.Nat.Log

namespace Erdos708
open Finset

/-- The distinct positive prime powers in [1,M] bound the total
number of layers at which floor losses are charged. -/
theorem total_prime_power_layers_le (M : ℕ) (P : Finset ℕ) (mp : 0 < M)
    (primes : ∀ p ∈ P, p.Prime) : (∑ p ∈ P, Nat.log p M) ≤ M := by
  let T := P.sigma (fun p => Icc 1 (Nat.log p M))
  have size : T.card = ∑ p ∈ P, Nat.log p M := by simp [T,card_sigma,Nat.card_Icc]
  rw [← size]
  have step : T.card ≤ (Icc 1 M).card := by
    apply card_le_card_of_injOn (fun i : (Σ _ : ℕ, ℕ) => i.1^i.2)
    · intro i hi
      obtain ⟨hp,hj⟩ := mem_sigma.mp hi
      refine mem_Icc.mpr ⟨pow_pos (primes _ hp).pos _,?_⟩
      exact (Nat.pow_le_pow_right (primes _ hp).pos (mem_Icc.mp hj).2).trans
        (Nat.pow_log_le_self _ mp.ne')
    · rintro ⟨p,j⟩ hi ⟨q,k⟩ hk eq
      obtain ⟨hp,hj⟩ := mem_sigma.mp hi
      obtain ⟨hq,hk⟩ := mem_sigma.mp hk
      change p^j = q^k at eq
      have h := congrArg (fun b : ℕ => b.factorization p) eq
      change (p^j).factorization p = (q^k).factorization p at h
      rw [(primes p hp).factorization_pow,(primes q hq).factorization_pow] at h
      have pq : p = q := by
        by_contra ne
        have jpos := (mem_Icc.mp hj).1
        simp [Finsupp.single_apply, ne, Ne.symm ne] at h
        change 1 ≤ j at jpos
        omega
      subst q
      have same := Nat.pow_right_injective (primes p hp).two_le eq
      subst k
      rfl
  simpa using step

/-- A per-prime bound for the geometric tail past M. -/
theorem reciprocal_layers_log_lower (M p : ℕ) (mp : 0 < M) (pp : p.Prime) :
    1/((p : ℝ)-1) - 2/(M : ℝ) ≤ ∑ j ∈ Icc 1 (Nat.log p M), 1/(p : ℝ)^j := by
  let J := Nat.log p M
  let x : ℝ := (p : ℝ)⁻¹
  have p2 : (2 : ℝ) ≤ p := by exact_mod_cast pp.two_le
  have p0 : (0 : ℝ) < p := by linarith
  have x0 : 0 < x := inv_pos.mpr p0
  have x2 : x ≤ 1/2 := by
    dsimp [x]
    simpa using (inv_le_inv₀ p0 (by norm_num : (0 : ℝ) < 2)).mpr p2
  have xp : 0 < 1-x := by linarith
  have M0 : (0 : ℝ) < M := by exact_mod_cast mp
  have eq : Ico 1 (J+1) = Icc 1 J := by
    ext j
    simp only [mem_Ico,mem_Icc]
    omega
  have geo := geom_sum_Ico' (show x ≠ 1 by linarith) (show 1 ≤ J+1 by omega)
  rw [eq,pow_one] at geo
  have upper : (M : ℝ) ≤ (p : ℝ)^(J+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self pp.one_lt M).le
  have tail : x^(J+1)/(1-x) ≤ 2/(M : ℝ) := by
    have small : x^(J+1) ≤ (M : ℝ)⁻¹ := by
      dsimp [x]
      rw [inv_pow]
      exact (inv_le_inv₀ (by positivity) M0).mpr upper
    have inv : (1-x)⁻¹ ≤ 2 := by
      have h : (1/2 : ℝ) ≤ 1-x := by linarith
      simpa using (inv_le_inv₀ xp (by norm_num : (0 : ℝ) < 1/2)).mpr h
    simpa only [div_eq_mul_inv, mul_comm] using
      (mul_le_mul small inv (inv_nonneg.mpr xp.le) (inv_nonneg.mpr M0.le))
  have main : x/(1-x) = 1/((p : ℝ)-1) := by
    have dx : 1-x ≠ 0 := xp.ne'
    dsimp [x] at dx ⊢
    field_simp [p0.ne',dx,show (p : ℝ)-1 ≠ 0 by linarith]
  change _ ≤ ∑ j ∈ Icc 1 J, 1/(p : ℝ)^j
  simp_rw [one_div, ← inv_pow]
  change _ ≤ ∑ j ∈ Icc 1 J, x^j
  rw [geo,sub_div,main]
  simpa only [one_div] using sub_le_sub_left tail (1/((p : ℝ)-1))

/-- The lower first moment with an absolute floor and tail error. -/
theorem canonical_load_first_moment_lower (M : ℕ) (P : Finset ℕ) (w : ℕ → ℝ)
    (mp : 0 < M) (primes : ∀ p ∈ P, p.Prime) (rangeP : ∀ p ∈ P, p ≤ M)
    (weights : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) :
    let μ := ∑ p ∈ P, w p/((p : ℝ)-1)
    let X := load P (fun b p => (b.factorization p : ℝ)) w
    μ-3 ≤ (∑ b ∈ window 0 M, X b)/M := by
  dsimp only
  let V := window 0 M
  let J := fun p => Nat.log p M
  have m0 : (0 : ℝ) < M := by exact_mod_cast mp
  have cardP : P.card ≤ M := by
    have sub : P ⊆ Icc 1 M := fun p hp => mem_Icc.mpr ⟨(primes p hp).pos,rangeP p hp⟩
    simpa using card_le_card sub
  have pbound (p : ℕ) (hp : p ∈ P) :
      1/((p : ℝ)-1) - (2+(J p : ℝ))/M ≤ (∑ b ∈ V, (b.factorization p : ℝ))/M := by
    have pp := primes p hp
    have cap (b : ℕ) (hb : b ∈ V) : b.factorization p ≤ J p := by
      have h := mem_Ioc.mp hb
      exact Nat.le_log_of_pow_le pp.one_lt
        ((Nat.le_of_dvd h.1 ((pp.pow_dvd_iff_le_factorization h.1.ne').mpr le_rfl)).trans (by simpa using h.2))
    have low := (canonical_valuation_first_moment M p (J p) mp pp cap).1
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at low
    have tail := reciprocal_layers_log_lower M p mp pp
    change _ ≤ ∑ j ∈ Icc 1 (J p), _ at tail
    rw [add_div]
    rw [show (J p : ℝ)*(1/(M : ℝ)) = (J p : ℝ)/M by ring] at low
    linarith only [low,tail]
  have combined : (∑ p ∈ P, (w p/((p : ℝ)-1) - (2+(J p : ℝ))/M)) ≤
      (∑ b ∈ V, load P (fun b p => (b.factorization p : ℝ)) w b)/M := by
    simp only [load]
    rw [sum_comm (s := V)]
    simp only [← mul_sum, div_eq_mul_inv, sum_mul]
    apply sum_le_sum
    intro p hp
    have err : 0 ≤ (2+(J p : ℝ))/(M : ℝ) := by positivity
    have h := mul_le_mul_of_nonneg_left (pbound p hp) (weights p hp).1
    have l := mul_le_mul_of_nonneg_right (weights p hp).2 err
    rw [one_mul] at l
    simp only [div_eq_mul_inv, mul_sub, mul_assoc] at h l ⊢
    linarith only [h,l]
  have loss : (∑ p ∈ P, (2+(J p : ℝ))/M) ≤ 3 := by
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, sum_add_distrib]
    simp only [sum_const, nsmul_eq_mul]
    apply (div_le_iff₀ m0).mpr
    have c : (P.card : ℝ) ≤ M := by exact_mod_cast cardP
    have j : (∑ p ∈ P, (J p : ℝ)) ≤ M := by
      exact_mod_cast total_prime_power_layers_le M P mp primes
    linarith only [c,j]
  rw [sum_sub_distrib] at combined
  linarith only [loss,combined]

end Erdos708
