import Erdos708.WeightedExponential
import Erdos708.WeightedStability

namespace Erdos708
open Finset

/-- The total price mean stays bounded for nonnegative objective values
when the source occupies at most half of the canonical bank. -/
theorem canonical_price_mean_le (A P : Finset ℕ) (M s : ℕ) (w : ℕ → ℝ)
    (mp : 0 < M) (aBounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (half : 2*A.card ≤ M) (primes : ∀ p ∈ P, p.Prime) (rangeP : ∀ p ∈ P, p ≤ M)
    (weights : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1)
    (good : 0 ≤ objective A (window s M) (load P (fun b p => (b.factorization p : ℝ)) w)) :
    (∑ p ∈ P, w p/((p : ℝ)-1)) ≤ 32 := by
  let V := window 0 M
  let I := window s M
  let X := load P (fun (b : ℕ) p => (b.factorization p : ℝ)) w
  let μ := ∑ p ∈ P, w p/((p : ℝ)-1)
  have vsize : V.card = M := by simp [V,window]
  have isize : I.card = M := by simp [I,window]
  have sub : A ⊆ V := fun b hb => mem_Ioc.mpr ⟨(aBounds b hb).1,by simpa using (aBounds b hb).2⟩
  have dom := weighted_load_unshifted_le_shifted M s P w (fun p hp => (weights p hp).1)
  have lower := canonical_load_first_moment_lower M P w mp primes rangeP weights
  have second := canonical_load_second_moment M P w mp primes weights
  obtain ⟨lo,up⟩ := half_density_moment_inequalities A V I X μ 3 sub
    (card_pos.mp (vsize.symm ▸ mp)) (isize.trans vsize.symm) (vsize.symm ▸ half)
    dom good (by simpa only [vsize] using lower) (by simpa only [vsize] using second)
  change μ ≤ 32
  by_contra! large
  have nonneg : 0 ≤ μ-(3+1) := by linarith only [large]
  have sq := (pow_le_pow_left₀ nonneg lo 2).trans up
  have q : 0 ≤ (μ-32)*μ := mul_nonneg (by linarith only [large]) (by linarith only [large])
  nlinarith only [sq,q,large]

/-- The weighted optimum is stable under removal of m source entries.
The absolute constant is given explicitly, uniformly in the target shift. -/
theorem weighted_stability (A B P : Finset ℕ) (M s : ℕ)
    (aBounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) (bBounds : ∀ b ∈ B, 0 < b ∧ b ≤ M)
    (half : 2*A.card ≤ M) (omitted : (A \ B).Nonempty)
    (primes : ∀ p ∈ P, p.Prime) (rangeP : ∀ p ∈ P, p ≤ M) :
    let m : ℝ := (A \ B).card
    weightedOptimum A (window s M) P ≤ weightedOptimum B (window s M) P +
      (32/Real.log (3/2))*m*Real.log (Real.exp 1*M/m) := by
  dsimp only
  let θ := Real.log (3/2)
  let V := window 0 M
  let C := Real.exp 32
  let m : ℝ := (A \ B).card
  have θp : 0 < θ := Real.log_pos (by norm_num)
  have Cp : 0 < C := Real.exp_pos _
  have C1 : 1 ≤ C := Real.one_le_exp_iff.mpr (by norm_num)
  have vsize : V.card = M := by simp [V,window]
  have sub : A \ B ⊆ V := fun b hb => mem_Ioc.mpr
    ⟨(aBounds b (mem_sdiff.mp hb).1).1, by simpa using (aBounds b (mem_sdiff.mp hb).1).2⟩
  have mn : 0 < (A \ B).card := card_pos.mpr omitted
  have mp : 0 < m := by dsimp [m]; exact_mod_cast mn
  have card : (A \ B).card ≤ M := vsize ▸ card_le_card sub
  have Mp : 0 < M := mn.trans_le card
  have Mr : (0 : ℝ) < M := by exact_mod_cast Mp
  have mr : m ≤ (M : ℝ) := by dsimp [m]; exact_mod_cast card
  have stability := weightedOptimum_stability_of_moment A B P s M θ C aBounds bBounds
    omitted θp C1 (by
      intro w weights
      dsimp only
      intro good
      have mean := canonical_price_mean_le A P M s w Mp aBounds half primes rangeP weights good
      have mom := (canonical_load_exponential_moment M P w Mp primes weights).trans
        (Real.exp_le_exp.mpr mean)
      rw [show (window 0 M).card = M from vsize]
      exact (div_le_iff₀ Mr).mp mom)
  apply stability.trans
  apply add_le_add_left
  change m/θ * Real.log (C*(V.card : ℝ)/m) ≤ (32/θ)*m*Real.log (Real.exp 1*M/m)
  rw [vsize, mul_div_assoc, mul_div_assoc, Real.log_mul Cp.ne' (div_pos Mr mp).ne',
    Real.log_mul (Real.exp_pos 1).ne' (div_pos Mr mp).ne']
  simp only [Real.log_exp, show Real.log C = 32 from Real.log_exp _]
  have hlog : 0 ≤ Real.log ((M : ℝ)/m) := Real.log_nonneg ((le_div_iff₀ mp).mpr (by simpa))
  have h : 32+Real.log ((M : ℝ)/m) ≤ 32*(1+Real.log ((M : ℝ)/m)) := by linarith
  calc
    _ ≤ m/θ*(32*(1+Real.log ((M : ℝ)/m))) := mul_le_mul_of_nonneg_left h (div_nonneg mp.le θp.le)
    _ = _ := by ring

/-- Stability in the report's common price cube of all primes up to M. -/
theorem weighted_optimum_stability (A B : Finset ℕ) (M s : ℕ)
    (aBounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) (bBounds : ∀ b ∈ B, 0 < b ∧ b ≤ M)
    (half : 2*A.card ≤ M) (omitted : (A \ B).Nonempty) :
    let P := (Icc 1 M).filter Nat.Prime
    let m : ℝ := (A \ B).card
    weightedOptimum A (window s M) P ≤ weightedOptimum B (window s M) P +
      (32/Real.log (3/2))*m*Real.log (Real.exp 1*M/m) :=
  weighted_stability A B _ M s aBounds bBounds half omitted
    (fun _ hp => (mem_filter.mp hp).2) (fun _ hp => (mem_Icc.mp (mem_filter.mp hp).1).2)

/-- The logarithmic error is at most twice the geometric mean of the
omission count and bank length. -/
theorem deletion_log_le_sqrt (m M : ℝ) (mp : 0 < m) (size : m ≤ M) :
    m*Real.log (Real.exp 1*M/m) ≤ 2*Real.sqrt (m*M) := by
  have Mp := mp.trans_le size
  let r := M/m
  have rp : 0 < r := div_pos Mp mp
  have sp := Real.sqrt_pos.2 rp
  have logEq : Real.log r = 2*Real.log (Real.sqrt r) := by
    simpa [Real.sq_sqrt rp.le] using Real.log_pow (Real.sqrt r) 2
  have l : 1 + Real.log r ≤ 2*Real.sqrt r := by
    rw [logEq]
    linarith only [Real.log_le_sub_one_of_pos sp]
  rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' rp.ne',Real.log_exp]
  calc
    _ ≤ m*(2*Real.sqrt r) := mul_le_mul_of_nonneg_left l mp.le
    _ = _ := by
      have er : m*Real.sqrt r = Real.sqrt (m*M) := by
        calc
          _ = Real.sqrt (m^2)*Real.sqrt r := by rw [Real.sqrt_sq mp.le]
          _ = _ := by
            rw [← Real.sqrt_mul (sq_nonneg m)]
            congr 1
            dsimp [r]
            field_simp [mp.ne']
            ring
      calc
        _ = 2*(m*Real.sqrt r) := by ring
        _ = _ := by rw [er]

/-- The square-root error is useful when the omission count is
sublinear and the canonical bank length is linear in the source size. -/
theorem weighted_stability_sqrt (A B P : Finset ℕ) (M s : ℕ)
    (aBounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) (bBounds : ∀ b ∈ B, 0 < b ∧ b ≤ M)
    (half : 2*A.card ≤ M) (omitted : (A \ B).Nonempty)
    (primes : ∀ p ∈ P, p.Prime) (rangeP : ∀ p ∈ P, p ≤ M) :
    weightedOptimum A (window s M) P ≤ weightedOptimum B (window s M) P +
      (64/Real.log (3/2))*Real.sqrt (((A \ B).card : ℝ)*M) := by
  have pos : (0 : ℝ) < (A \ B).card := by exact_mod_cast card_pos.mpr omitted
  have sub : A \ B ⊆ window 0 M := fun a ha =>
    mem_Ioc.mpr ⟨(aBounds a (mem_sdiff.mp ha).1).1, by simpa using (aBounds a (mem_sdiff.mp ha).1).2⟩
  have sz : (A \ B).card ≤ M := by simpa [window] using card_le_card sub
  have e := deletion_log_le_sqrt ((A \ B).card : ℝ) (M : ℝ) pos (by exact_mod_cast sz)
  have θp : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  apply (weighted_stability A B P M s aBounds bBounds half omitted primes rangeP).trans
  apply add_le_add_left
  convert mul_le_mul_of_nonneg_left e (show 0 ≤ 32/Real.log (3/2) by positivity) using 1 <;> ring

end Erdos708
