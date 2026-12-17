import Erdos708.ValuationMoments
import Mathlib.Data.Nat.GCD.BigOperators

namespace Erdos708
open Finset

private theorem coprime_prod_dvd {ι : Type*} (S : Finset ι) (f : ι → ℕ) (b : ℕ)
    (cop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (f i).Coprime (f j))
    (d : ∀ i ∈ S, f i ∣ b) : (∏ i ∈ S, f i) ∣ b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S outside ih =>
    rw [prod_insert outside]
    apply (Nat.Coprime.prod_right (fun j hj => cop i (mem_insert_self _ _) j
      (mem_insert_of_mem hj) (fun eq => outside (eq.symm ▸ hj)))).mul_dvd_of_dvd_of_dvd
    · exact d i (mem_insert_self _ _)
    · exact ih (fun a ha c hc => cop a (mem_insert_of_mem ha) c (mem_insert_of_mem hc))
        (fun a ha => d a (mem_insert_of_mem ha))

/-- The canonical average of a product of nonnegative divisor-layer sums
is bounded by the product of local sums weighted by reciprocal moduli. -/
theorem canonical_divisor_layer_product (M : ℕ) (P : Finset ℕ) (J : ℕ → ℕ)
    (c : ℕ → ℕ → ℝ) (mp : 0 < M) (primes : ∀ p ∈ P, p.Prime)
    (nonneg : ∀ p ∈ P, ∀ j ∈ range (J p+1), 0 ≤ c p j) :
    (∑ b ∈ window 0 M, ∏ p ∈ P, ∑ j ∈ range (J p+1), if p^j ∣ b then c p j else 0)/M ≤
      ∏ p ∈ P, ∑ j ∈ range (J p+1), c p j/(p : ℝ)^j := by
  classical
  let V := window 0 M
  let f := fun (k : ∀ p ∈ P, ℕ) (p : {p // p ∈ P}) => p.val ^ k p.val p.property
  let q := fun k => ∏ p ∈ P.attach, f k p
  let C := fun (k : ∀ p ∈ P, ℕ) => ∏ p ∈ P.attach, c p.val (k p.val p.property)
  have m0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  simp_rw [Finset.prod_sum]
  rw [sum_comm]
  simp only [div_eq_mul_inv, sum_mul]
  apply sum_le_sum
  intro k hk
  have cf : 0 ≤ C k := prod_nonneg fun p _ => nonneg p.val p.property _
    (mem_pi.mp hk p.val p.property)
  have qp : 0 < q k := prod_pos fun p _ => pow_pos (primes p.val p.property).pos _
  have dvd (b : ℕ) (h : ∀ p : {p // p ∈ P}, f k p ∣ b) : q k ∣ b := by
    apply coprime_prod_dvd
    · intro a ha d hd ne
      exact ((Nat.coprime_primes (primes a.val a.property) (primes d.val d.property)).mpr
        (fun eq => ne (Subtype.ext eq))).pow _ _
    · exact fun p _ => h p
  have step (b : ℕ) :
      (∏ p ∈ P.attach, if f k p ∣ b then c p.val (k p.val p.property) else 0) ≤
      if q k ∣ b then C k else 0 := by
    by_cases all : ∀ p : {p // p ∈ P}, f k p ∣ b
    · simp only [all,if_true,if_pos (dvd b all),C,le_refl]
    · push_neg at all
      obtain ⟨p,hp⟩ := all
      rw [prod_eq_zero (mem_attach _ p) (if_neg hp)]
      split <;> first | exact cf | exact le_rfl
  rw [← sum_mul]
  calc
    _ ≤ (∑ b ∈ V, if q k ∣ b then C k else 0)*(M : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right (sum_le_sum (fun b _ => step b)) (inv_nonneg.mpr m0)
    _ = C k*((countLevel V (q k) : ℝ)/M) := by
      rw [← sum_filter, sum_const,nsmul_eq_mul]
      simp only [countLevel, div_eq_mul_inv]
      ring
    _ ≤ C k*(1/(q k : ℝ)) :=
      mul_le_mul_of_nonneg_left (canonical_multiple_density M (q k) mp qp).2 cf
    _ = _ := by
      simp [C,q,f,div_eq_mul_inv,prod_mul_distrib,prod_inv_distrib,one_mul]

end Erdos708
