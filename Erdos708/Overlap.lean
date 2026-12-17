import Erdos708.ProductRounding
import Erdos708.ArithmeticMoments

namespace Erdos708
open Finset Filter

/-- Chebyshev bound with an extra unit for the unconditional Boolean count.
Only the primorial estimate is needed above the square root. -/
theorem prime_count_log_bound (M : ℕ) (hm : 1 < M) :
    (1+((primesTo M).card : ℝ))*Real.log M ≤ (6+2*Real.log 4)*M := by
  let Z := M.sqrt+1
  let P := primesTo M
  let T := P.filter (fun p => Z ≤ p)
  have mp : (1 : ℝ) < M := by exact_mod_cast hm
  have pos := lt_trans zero_lt_one hm
  have mp' : (0 : ℝ) < M := by exact_mod_cast pos
  have lp := Real.log_pos mp
  have z : 1 < Z := Nat.succ_lt_succ (Nat.sqrt_pos.mpr pos)
  have sub : P ⊆ range Z ∪ T := by
    intro p hp
    rcases lt_or_ge p Z with small|big
    · exact mem_union_left _ (mem_range.mpr small)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,big⟩)
  have c : (P.card : ℝ) ≤ (Z : ℝ)+T.card := by
    have h := (card_le_card sub).trans (card_union_le _ _)
    rw [card_range] at h
    exact_mod_cast h
  have large := large_prime_count_log_le T Z M z
    (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2)
    (fun p hp => ⟨(mem_filter.mp hp).2,Nat.le_of_lt_succ
      (mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1)⟩)
  have z2 : (M : ℝ) ≤ (Z : ℝ)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' M).le
  have lz := Real.log_le_log mp' z2
  rw [Real.log_pow,Nat.cast_ofNat] at lz
  have tail : (T.card : ℝ)*Real.log M ≤ 2*(M*Real.log 4) := by
    linarith only [mul_le_mul_of_nonneg_left lz (Nat.cast_nonneg (α := ℝ) T.card),large]
  have root : (M.sqrt : ℝ) ≤ Real.sqrt M :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (show M.sqrt^2 ≤ M by simpa [sq] using Nat.sqrt_le M))
  have root1 : (1 : ℝ) ≤ Real.sqrt M := Real.le_sqrt_of_sq_le (by linarith)
  have small : 1+(Z : ℝ) ≤ 3*Real.sqrt M := by
    dsimp [Z]
    rw [Nat.cast_add,Nat.cast_one]
    linarith
  have l : Real.log M ≤ 2*Real.sqrt M := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 mp')
    rw [Real.log_sqrt mp'.le] at h
    linarith
  have low := mul_le_mul small l lp.le (by positivity)
  have h := mul_le_mul_of_nonneg_right c lp.le
  change (1+(P.card : ℝ))*Real.log M ≤ _
  linarith only [low,h,tail,Real.sq_sqrt mp'.le]

/-- Uniform finite version of the overlap corollary. -/
theorem overlap_bound (A : Finset ℕ) (M s k : ℕ) (d : Fin k → ℕ)
    (F : (Fin k → Bool) → Bool) (D : ℝ)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) (hn : 0 < A.card)
    (half : 2*A.card ≤ M) (linear : (M : ℝ)/A.card ≤ D) :
    let B := booleanBank d F 0 M
    (tau A (window s M) : ℝ)/A.card ≤ (B.card : ℝ)/A.card +
      2*(6+2*Real.log 4)*D*((3:ℝ)^k/Real.log M) +
      (64/Real.log (3/2))*(Real.sqrt (((A \ B).card : ℝ)*M)/A.card) := by
  let B := booleanBank d F 0 M
  let p : ℝ := (primesTo M).card
  let C := 6+2*Real.log 4
  let r := (3:ℝ)^k
  have hm : 1 < M := by omega
  have n : (0:ℝ) < A.card := by exact_mod_cast hn
  have lp := Real.log_pos (by exact_mod_cast hm : (1:ℝ) < M)
  have c : 0 ≤ C := by dsimp [C]; positivity
  have one : 1 ≤ r := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3)
  have h : p ≤ r*(1+p) :=
    (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (by dsimp [p]; positivity) one)
  have cost : (r*(1+p)+p)/(A.card : ℝ) ≤ 2*C*D*(r/Real.log M) := by
    calc
      _ ≤ (2*r*(1+p))/(A.card : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [h]) n.le
      _ ≤ (2*r*(C*M/Real.log M))/(A.card : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((le_div_iff₀ lp).mpr (prime_count_log_bound M hm)) (by linarith)) n.le
      _ = 2*C*((M : ℝ)/A.card)*(r/Real.log M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left linear (by positivity))
        (div_nonneg (by linarith) lp.le)
  have upper := (product_lp_sandwich A M s bounds).2.trans
    (add_le_add_right (weightedOptimum_le_booleanBank A (primesTo M) k d F s M bounds half
      (fun _ hp => (mem_filter.mp hp).2)
      (fun _ hp => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1))) p)
  refine (div_le_div_of_nonneg_right upper n.le).trans ?_
  dsimp only [B,r,C,p] at cost ⊢
  simp only [div_eq_mul_inv] at cost ⊢
  linarith only [cost]

/-- Overlap corollary with varying Boolean tests, no restrictions on their
common factors and a single asymptotic threshold valid for every shift. -/
theorem overlap_corollary {ι : Type*} {l : Filter ι}
    (A : ι → Finset ℕ) (M k : ι → ℕ) (d : ∀ i, Fin (k i) → ℕ)
    (F : ∀ i, (Fin (k i) → Bool) → Bool) (D : ℝ)
    (bounds : ∀ i, ∀ a ∈ A i, 0 < a ∧ a ≤ M i) (hn : ∀ i, 0 < (A i).card)
    (half : ∀ i, 2*(A i).card ≤ M i) (linear : ∀ i, (M i : ℝ)/(A i).card ≤ D)
    (tests : Tendsto (fun i => (3:ℝ)^(k i)/Real.log (M i)) l (nhds 0))
    (omitted : Tendsto (fun i => (((A i) \ booleanBank (d i) (F i) 0 (M i)).card : ℝ) /
      (A i).card) l (nhds 0))
    (size : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l,
      ((booleanBank (d i) (F i) 0 (M i)).card : ℝ)/(A i).card ≤ 2+δ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ s : ℕ,
      (tau (A i) (window s (M i)) : ℝ) ≤ (2+ε)*(A i).card := by
  let m := fun i => (((A i) \ booleanBank (d i) (F i) 0 (M i)).card : ℝ)
  let n := fun i => ((A i).card : ℝ)
  have pos (i : ι) : 0 < n i := by dsimp [n]; exact_mod_cast hn i
  have del := normalized_deletion_error_tendsto_zero m (fun i => M i) n D pos
    (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) linear omitted
  have err := (tests.const_mul (2*(6+2*Real.log 4)*D)).add (del.const_mul (64/Real.log (3/2)))
  simp only [mul_zero,add_zero] at err
  intro ε ep
  have h : 0 < ε/2 := half_pos ep
  filter_upwards [size _ h, err.eventually_lt_const h] with i bi ei
  intro s
  refine (div_le_iff₀ (pos i)).mp ((overlap_bound (A i) (M i) s (k i) (d i) (F i) D
    (bounds i) (hn i) (half i) (linear i)).trans ?_)
  dsimp only [m,n] at ei ⊢
  linarith only [bi,ei]

end Erdos708
