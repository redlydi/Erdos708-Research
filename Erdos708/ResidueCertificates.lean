import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Int.ModEq
import Erdos708.BoundedShiftLoad

namespace Erdos708
open Finset Polynomial

/-- The arithmetic transfer in the shift certificate: if h divides the
certificate at s and at a target position s+i it divides the target
integer, then h divides the certificate at the small argument −i. -/
theorem dvd_eval_neg_of_dvd_shift (F : ℤ[X]) (s i h : ℕ)
    (cert : (h : ℤ) ∣ F.eval s) (hits : h ∣ s+i) :
    h ∣ (F.eval (-(i : ℤ))).natAbs := by
  have shift : (s : ℤ) ≡ -(i : ℤ) [ZMOD (h : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show -(i : ℤ) - s = -((s : ℤ) + i) by ring, dvd_neg]
    exact_mod_cast hits
  have evalEq : F.eval s ≡ F.eval (-(i : ℤ)) [ZMOD (h : ℤ)] := by
    rw [F.eval_eq_sum_range, F.eval_eq_sum_range]
    let f := fun j => F.coeff j * (s : ℤ)^j
    let g := fun j => F.coeff j * (-(i : ℤ))^j
    change (∑ j ∈ _, f j) ≡ (∑ j ∈ _, g j) [ZMOD (h : ℤ)]
    generalize (range (F.natDegree + 1)) = R
    induction R using Finset.cons_induction with
    | empty => simp
    | cons j R mem ih =>
      rw [sum_cons, sum_cons]
      exact ((shift.pow j).mul_left (F.coeff j)).add ih
  have div : (h : ℤ) ∣ F.eval (-(i : ℤ)) :=
    Int.modEq_zero_iff_dvd.mp (evalEq.symm.trans cert.modEq_zero_int)
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr div

/-- Positions where the polynomial evaluates to zero are the exceptional
positions removed from the target window. Their number is at most its degree. -/
theorem polynomial_shift_roots_card (F : ℤ[X]) (nz : F ≠ 0) (s M : ℕ) :
    ((window s M).filter (fun b => F.eval (-((b-s : ℕ) : ℤ)) = 0)).card ≤ F.natDegree := by
  classical
  let V := (window s M).filter (fun b => F.eval (-((b-s : ℕ) : ℤ)) = 0)
  let f := fun b : ℕ => -((b-s : ℕ) : ℤ)
  have injective : Set.InjOn f (↑V : Set ℕ) := by
    intro b hb c hc eq
    have bp := (mem_Ioc.mp (mem_filter.mp hb).1).1
    have cp := (mem_Ioc.mp (mem_filter.mp hc).1).1
    have sub : b-s = c-s := by exact_mod_cast neg_injective eq
    omega
  have sub : (V.image f).val ⊆ F.roots := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (Finset.mem_val.mp hx)
    exact (Polynomial.mem_roots nz).mpr (mem_filter.mp hb).2
  calc
    _ = (V.image f).card := (card_image_of_injOn injective).symm
    _ ≤ _ := Polynomial.card_le_degree_of_subset_roots sub

private theorem natAbs_sum_bound {ι : Type*} (R : Finset ι) (f : ι → ℤ) :
    (∑ j ∈ R, f j).natAbs ≤ ∑ j ∈ R, (f j).natAbs := by
  induction R using Finset.cons_induction with
  | empty => simp
  | cons j R mem ih =>
    rw [sum_cons, sum_cons]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- The integer certificate at a small argument has polynomial size
uniformly in the actual shift. -/
theorem polynomial_eval_neg_natAbs_le (F : ℤ[X]) (M D K i : ℕ)
    (mp : 0 < M) (ip : i ≤ M) (deg : F.natDegree ≤ D)
    (coeff : ∀ j, (F.coeff j).natAbs ≤ M^K) :
    (F.eval (-(i : ℤ))).natAbs ≤ (D+1)*M^(D+K) := by
  rw [F.eval_eq_sum_range' (n := D+1) (by omega)]
  refine (natAbs_sum_bound _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range (D+1), M^(D+K) := by
      apply sum_le_sum
      intro j hj
      have jD : j ≤ D := Nat.le_of_lt_succ (mem_range.mp hj)
      have p : i^j ≤ M^D := (Nat.pow_le_pow_left ip j).trans (Nat.pow_le_pow_right mp jD)
      have prod := Nat.mul_le_mul (coeff j) p
      simpa [Int.natAbs_mul, Int.natAbs_pow, pow_add, Nat.mul_comm] using prod
    _ = _ := by simp

/-- The exact representatives left after excluding positions at roots. -/
def certificateExactList (F : ℤ[X]) (s M h : ℕ) : Finset ℕ :=
  (exactList s M h).filter (fun b => F.eval (-((b-s : ℕ) : ℤ)) ≠ 0)

/-- Excluding the exceptional positions reduces any exact list by at
most the degree of the certificate. -/
theorem certificate_list_loss (F : ℤ[X]) (nz : F ≠ 0) (s M h : ℕ) :
    (exactList s M h).card ≤ (certificateExactList F s M h).card + F.natDegree := by
  let root := fun b : ℕ => F.eval (-((b-s : ℕ) : ℤ)) = 0
  have le : ((exactList s M h).filter root).card ≤ ((window s M).filter root).card :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  have eq := filter_card_add_filter_neg_card_eq_card (s := exactList s M h) root
  change _ + (certificateExactList F s M h).card = _ at eq
  have bound := le.trans (polynomial_shift_roots_card F nz s M)
  omega

/-- The arithmetic list-size estimate pays for the exceptional roots
when the cutoff leaves enough space. -/
theorem certificate_list_lower (F : ℤ[X]) (nz : F ≠ 0) (s M h B D : ℕ)
    (hp : 0 < h) (bp : 0 < B) (deg : F.natDegree ≤ D)
    (divisors : h.divisors.card ≤ B) (large : 4*h*B*(B+D) ≤ M) :
    ((M : ℝ)/h)/(4*(B : ℝ)) ≤ (certificateExactList F s M h).card := by
  have d1 : 2*h*B^2 ≤ M := by
    calc
      _ = (2*h*B)*B := by ring
      _ ≤ (4*h*B)*(B+D) := Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
        (Nat.le_add_right _ _)
      _ ≤ _ := large
  have d2 : 4*h*B*D ≤ M := by
    exact (show 4*h*B*D ≤ 4*h*B*(B+D) by nlinarith).trans large
  have lower := exactList_lower_of_divisor_bound s M h B hp bp divisors d1
  have lost := (certificate_list_loss F nz s M h).trans (Nat.add_le_add_left deg _)
  have lostR : ((exactList s M h).card : ℝ) ≤
      ((certificateExactList F s M h).card : ℝ) + D := by exact_mod_cast lost
  have Dbound : (D : ℝ) ≤ ((M : ℝ)/h)/(4*(B : ℝ)) := by
    rw [div_div]
    apply (le_div_iff₀ (by positivity)).mpr
    have d2R : 4*(h : ℝ)*B*D ≤ M := by exact_mod_cast d2
    convert d2R using 1; ring
  have rel : ((M : ℝ)/h)/(2*(B : ℝ)) = 2*(((M : ℝ)/h)/(4*(B : ℝ))) := by ring
  rw [rel] at lower
  linarith

/-- At most one extra overflow per excluded point, in addition to the
usual shift error for unitary representatives. -/
theorem certificate_list_overflow (A : Finset ℕ) (F : ℤ[X]) (nz : F ≠ 0)
    (s M h μ : ℕ) (hp : 0 < h) (source : A ⊆ window 0 M)
    (freq : μ ≤ unitaryFrequency A h) :
    μ - (certificateExactList F s M h).card ≤ 2^h.primeFactors.card + F.natDegree := by
  have shiftError := exactList_overflow A s M h μ hp source freq
  have rootError := certificate_list_loss F nz s M h
  omega

/-- At each retained point the load of additional labels is controlled
by the divisors of the small integer certificate for that position. -/
theorem certificate_additional_point_load {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (U : Finset Slot) (sub : U ⊆ A ×ˢ (univ : Finset Bool))
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (F : ℤ[X]) (s b : ℕ) (hb : b ∈ window s M)
    (cert : ∀ h, 0 < additionalFrequency slots U h → (h : ℤ) ∣ F.eval s)
    (c : ℝ) (mp : 0 < M) (wp : 0 < W) (cp : 0 < c)
    (lists : ∀ h, 0 < additionalFrequency slots U h → 0 < h →
      c*((M : ℝ)/h) ≤ (certificateExactList F s M h).card) :
    let V := b.divisors.filter (fun h => b ∈ certificateExactList F s M h ∧
      0 < additionalFrequency slots U h)
    let z := (F.eval (-((b-s : ℕ) : ℤ))).natAbs
    (∑ h ∈ V, (additionalFrequency slots U h : ℝ)/(certificateExactList F s M h).card) ≤
      (z.divisors.card : ℝ)*((A.card : ℝ)/(c*W)) := by
  dsimp only
  apply le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
    (additional_divisor_load slots U sub bounds _ (fun h => (certificateExactList F s M h).card)
      c mp wp cp lists)
  intro h hm
  obtain ⟨hbdiv,he,hf⟩ := mem_filter.mp hm
  have nz := (mem_filter.mp he).2
  have eq : s+(b-s) = b := by have := (mem_Ioc.mp hb).1; omega
  have hd : h ∣ s+(b-s) := by
    rw [eq]
    exact (Nat.mem_divisors.mp hbdiv).1
  exact Nat.mem_divisors.mpr
    ⟨dvd_eval_neg_of_dvd_shift F s (b-s) h (cert h hf) hd, by simpa using nz⟩

end Erdos708
