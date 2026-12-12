import Erdos708.DenseFactorial
import Mathlib.Data.Real.Sqrt

namespace Erdos708
open Finset

/-- A quantitative upper bound forcing limsup S ≤ 1 when t approaches
one and the number of moduli is sublinear. Center on 2S over the source. -/
theorem saturated_mass_upper (M : ℕ) (Q A : Finset ℕ) (mp : 0 < M)
    (pos : ∀ q ∈ Q, 0 < q) (cop : ∀ q ∈ Q, ∀ p ∈ Q, q ≠ p → Nat.Coprime q p)
    (bank : A ⊆ window 0 M) (half : 2*A.card ≤ M)
    (t : ℝ) (ht : 0 ≤ t)
    (sat : ∀ q ∈ Q, t*(countLevel (window 0 M) q : ℝ) ≤ countLevel A q) :
    (4*t-3)*reciprocalMass Q ≤ 1+4*t*(Q.card/(M:ℝ)) := by
  let S := reciprocalMass Q
  let Z := saturationLoad Q
  have mr : (0:ℝ) < M := by exact_mod_cast mp
  have sn : 0 ≤ S := sum_nonneg fun _ _ => by positivity
  rcases sn.eq_or_lt with eq|sp
  · change _*S ≤ _
    rw [← eq,mul_zero]
    positivity
  have low (q : ℕ) (hq : q ∈ Q) :
      t*(1/(q : ℝ)-1/(M : ℝ)) ≤ (countLevel A q : ℝ)/M := by
    refine (mul_le_mul_of_nonneg_left (canonical_multiple_density M q mp (pos q hq)).1 ht).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (sat q hq) mr.le
  have first : t*(S-Q.card/(M:ℝ)) ≤ (∑ b ∈ A, Z b)/(M:ℝ) := by
    have h := sum_le_sum low
    unfold Z saturationLoad
    rw [sum_comm]
    simp only [sum_boole]
    simpa only [S,reciprocalMass,countLevel,← mul_sum,sum_sub_distrib,sum_const,
      nsmul_eq_mul,div_eq_mul_inv,one_mul,← sum_mul] using h
  have upper : (∑ b ∈ A, (Z b)^2)/(M:ℝ) ≤ S+S^2 := by
    have h := canonical_saturation_second_moment M mp Q ∅ (empty_subset _) pos cop
      (fun _ e => False.elim (not_mem_empty _ e))
    simp only [sum_empty,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero] at h
    exact (div_le_div_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg bank (fun _ _ _ => sq_nonneg _)) mr.le).trans
        (h.trans (sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)))
  have center : 0 ≤ (∑ b ∈ A, ((Z b)^2-4*S*Z b+4*S^2))/(M:ℝ) :=
    div_nonneg (sum_nonneg fun b _ => by nlinarith only [sq_nonneg (Z b-2*S)]) mr.le
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at center
  have size : 2*(A.card:ℝ)/M ≤ 1 := (div_le_one mr).mpr (by exact_mod_cast half)
  change (4*t-3)*S ≤ _
  apply le_of_mul_le_mul_left _ sp
  have i := mul_le_mul_of_nonneg_left first sp.le
  have j := mul_le_mul_of_nonneg_left size (sq_nonneg S)
  simp only [div_eq_mul_inv] at i j center upper ⊢
  linarith only [i,j,center,upper]

private theorem third_mono (M : ℕ) (U Q : Finset ℕ) (sub : U ⊆ Q) :
    factorialAverage M 1 U 3 ≤ factorialAverage M 1 Q 3 := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro b _
  simp only [one_dvd,if_true]
  let n := (U.filter (· ∣ b)).card
  let m := (Q.filter (· ∣ b)).card
  have eq (V : Finset ℕ) : saturationLoad V b = ((V.filter (· ∣ b)).card : ℝ) := by
    simp [saturationLoad,sum_boole]
  rw [eq,eq]
  have step (i : ℕ) : falling 3 (i:ℝ) ≤ falling 3 ((i+1:ℕ):ℝ) := by
    by_cases hi : i = 0
    · simp [hi,falling]
    have le : (1:ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
    simp only [falling,Nat.cast_add,Nat.cast_one]
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sub_nonneg.mpr le)]
  exact monotone_nat_of_le_succ (f := fun i => falling 3 (i:ℝ)) step
    (show n ≤ m from card_le_card (filter_subset_filter _ sub))

/-- Simultaneous large- and small-modulus losses in the dense argument.
Take T above the square root and U below the fifth root of M. -/
theorem saturation_tail_bounds (M : ℕ) (Q T U A : Finset ℕ) (mp : 0 < M)
    (sub : T ⊆ Q) (small : U ⊆ Q \ T)
    (pos : ∀ q ∈ Q, 0 < q) (cop : ∀ q ∈ Q, ∀ p ∈ Q, q ≠ p → Nat.Coprime q p)
    (large : ∀ q ∈ T, ∀ r ∈ T, q ≠ r → M < q*r)
    (bank : A ⊆ window 0 M) (half : 2*A.card ≤ M)
    (t : ℝ) (ht : 0 ≤ t)
    (sat : ∀ q ∈ Q, t*(countLevel (window 0 M) q : ℝ) ≤ countLevel A q) :
    let S := reciprocalMass Q
    let E := S+S^2-4*t*(S-Q.card/(M:ℝ))+2
    reciprocalMass T ≤ Real.sqrt E ∧
      (max (reciprocalMass U - 3*Real.sqrt E) 0)^3 ≤
        Real.sqrt ((S^4+6*S^3+7*S^2+S)*E) + (U.card:ℝ)^3/M := by
  let S := reciprocalMass Q
  let E := S+S^2-4*t*(S-Q.card/(M:ℝ))+2
  let L := (∑ b ∈ window 0 M, (saturationLoad Q b - if b ∈ A then 2 else 0)^2)/(M:ℝ)
  let D := ∑ q ∈ Q \ T, ((1:ℝ)/q)^2
  have loss : L + (reciprocalMass T)^2 + D ≤ E :=
    saturation_rigidity M mp Q T A sub pos cop large bank half t ht sat
  have ln : 0 ≤ L := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have dn : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  have tn := sq_nonneg (reciprocalMass T)
  have lossT : (reciprocalMass T)^2 ≤ E := (le_add_of_nonneg_left ln).trans ((le_add_of_nonneg_right dn).trans loss)
  refine ⟨Real.le_sqrt_of_sq_le lossT,?_⟩
  have atom (q : ℕ) (hq : q ∈ U) : (1:ℝ)/q ≤ Real.sqrt E := by
    have d : ((1:ℝ)/q)^2 ≤ D :=
      single_le_sum (f := fun j : ℕ => ((1:ℝ)/j)^2) (fun _ _ => sq_nonneg _) (small hq)
    exact Real.le_sqrt_of_sq_le (d.trans ((le_add_of_nonneg_left (add_nonneg ln tn)).trans loss))
  have sn : 0 ≤ S := sum_nonneg fun _ _ => by positivity
  have third : factorialAverage M 1 Q 3 ≤ Real.sqrt ((S^4+6*S^3+7*S^2+S)*E) := by
    refine Real.le_sqrt_of_sq_le ((saturation_third_control M Q A mp pos cop).trans ?_)
    exact mul_le_mul_of_nonneg_left (show L ≤ E by linarith only [loss,dn,tn]) (by positivity)
  have uq : U ⊆ Q := small.trans sdiff_subset
  let r := max (reciprocalMass U - 3*Real.sqrt E) 0
  have room : r = 0 ∨ r + ((3:ℕ):ℝ)*Real.sqrt E ≤ reciprocalMass U := by
    unfold r
    norm_num
    rcases le_total (reciprocalMass U - 3*Real.sqrt E) 0 with h|h
    · exact Or.inl (sub_nonpos.mp h)
    · right
      rw [max_eq_left h]
      linarith
  have low := (factorial_average_bounds M 1 U 3 mp one_pos (fun q hq => pos q (uq hq))
    (fun i hi j hj => cop i (uq hi) j (uq hj)) (fun _ _ => Nat.coprime_one_left _)
    r (Real.sqrt E) (le_max_right _ _) (Real.sqrt_nonneg _) atom room).1
  rw [Nat.cast_one,div_one] at low
  exact sub_le_iff_le_add.mp (low.trans ((third_mono M U Q uq).trans third))

end Erdos708
