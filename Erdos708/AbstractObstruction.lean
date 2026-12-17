import Erdos708.Interpolation

namespace Erdos708
open Finset

private theorem mask_linear_bound (P : Finset ℕ) (a : Finset ℕ → ℝ) (c r : ℝ)
    (lo : 0 ≤ r) (hi : r ≤ 1)
    (minor : ∀ B ⊆ P, ∑ D ∈ B.powerset, a D ≤ c + B.card / (100:ℝ)) :
    ∑ D ∈ P.powerset, a D * r^D.card ≤ c + P.card*r/100 := by
  induction P using Finset.induction_on generalizing a c with
  | empty => simpa using minor ∅ (empty_subset _)
  | @insert p P hp ih =>
    let b := fun D => a D + a (insert p D)
    have x := ih a c (fun B h => minor B (h.trans (subset_insert p P)))
    have y := ih b (c+1/100) (by
      intro B h
      have z : p ∉ B := fun e => hp (h e)
      have u := minor (insert p B) (insert_subset_insert p h)
      rw [sum_powerset_insert z,card_insert_of_not_mem z,Nat.cast_add,Nat.cast_one] at u
      unfold b
      rw [sum_add_distrib]
      linarith)
    unfold b at y
    simp only [add_mul,sum_add_distrib] at y
    rw [sum_powerset_insert hp,card_insert_of_not_mem hp,Nat.cast_add,Nat.cast_one]
    have f : (∑ D ∈ P.powerset, a (insert p D)*r^(insert p D).card) =
        (∑ D ∈ P.powerset, a (insert p D)*r^D.card)*r := by
      rw [sum_mul]
      refine sum_congr rfl fun D h => ?_
      rw [card_insert_of_not_mem (show p ∉ D from fun e => hp (mem_powerset.mp h e)),
        pow_succ,mul_assoc]
    rw [f]
    linarith only [mul_le_mul_of_nonneg_left x (sub_nonneg.mpr hi),
      mul_le_mul_of_nonneg_left y lo]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem factorial_check :
    Nat.factorial 201 * (10^15 * 10000000^201) <
    (10000000+1-201)^201 * 90^201 := by
  norm_num [Nat.factorial]

private theorem choose_bound (n k a b : ℕ)
    (h : k.factorial * a < (n+1-k)^k*b) : a < n.choose k * b := by
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le k.factorial)
  rw [← mul_assoc,← Nat.descFactorial_eq_factorial_mul_choose]
  exact lt_of_lt_of_le h (Nat.mul_le_mul_right b (Nat.pow_sub_le_descFactorial n k))

private theorem large_choose :
    (10:ℕ)^15 * 10000000^201 < Nat.choose 10000000 201 * 90^201 :=
  choose_bound 10000000 201 _ _ factorial_check

private theorem top_delta (D : Finset ℕ) (h : D.card ≤ 201) :
    maskDelta (fun B => max ((B.card:ℝ)/100 - 2) 0) D =
      if D.card = 201 then 1/100 else 0 := by
  simp only [maskDelta]
  rw [sum_eq_single_of_mem D (mem_powerset.mpr (Subset.refl _))]
  · rw [Nat.sub_self,pow_zero,one_mul]
    split
    · next e => rw [e]; norm_num
    · next e =>
      have u : (D.card:ℝ) ≤ 200 := by exact_mod_cast (show D.card ≤ 200 by omega)
      exact max_eq_right (by linarith)
  · intro E he ne
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp he,ne⟩)
    have u : (E.card:ℝ) ≤ 200 := by exact_mod_cast (show E.card ≤ 200 by omega)
    rw [max_eq_right (by linarith : (E.card:ℝ)/100-2 ≤ 0),mul_zero]

/-- Joint thresholds §4.3. The abstract product functional on the feasible
interpolant exceeds 10^13, whereas every target minorant costs at most 0.9.
The labels have no arithmetic geometry. -/
theorem abstract_threshold_obstruction (P : Finset ℕ) (n : P.card = 10000000) :
    let r := (90:ℝ)/10000000
    (10:ℝ)^13 < (∑ D ∈ P.powerset.filter (fun D => D.card ≤ 201),
      maskDelta (fun B => max ((B.card:ℝ)/100-2) 0) D * r^D.card) ∧
    ∀ a : Finset ℕ → ℝ, (∀ B ⊆ P, ∑ D ∈ B.powerset, a D ≤ max ((B.card:ℝ)/100-1) 0) →
      ∑ D ∈ P.powerset, a D * r^D.card ≤ 9/10 := by
  dsimp only
  constructor
  · have f : (∑ D ∈ P.powerset.filter (fun D => D.card ≤ 201),
        maskDelta (fun B => max ((B.card:ℝ)/100-2) 0) D * ((90:ℝ)/10000000)^D.card) =
        ∑ _ ∈ powersetCard 201 P, (1:ℝ)/100*(90/10000000)^201 := by
      rw [← sum_filter_of_ne (p := fun D : Finset ℕ => D.card = 201) (by
        intro D h nz
        rw [top_delta D (mem_filter.mp h).2] at nz
        split at nz
        · assumption
        · simp at nz)]
      have e : (P.powerset.filter (fun D => D.card ≤ 201)).filter (fun D => D.card = 201) =
          powersetCard 201 P := by
        ext D
        simp only [mem_filter,mem_powerset,mem_powersetCard]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le⟩,h.2⟩⟩
      rw [e]
      refine sum_congr rfl fun D h => ?_
      have c := (mem_powersetCard.mp h).2
      rw [top_delta D c.le,c,if_pos rfl]
    rw [f,sum_const,nsmul_eq_mul,card_powersetCard,n,div_pow]
    have b : (10:ℝ)^15 * 10000000^201 < (Nat.choose 10000000 201:ℝ) * 90^201 := by
      exact_mod_cast large_choose
    rw [← mul_div_assoc,← mul_div_assoc,lt_div_iff₀ (by positivity)]
    linarith only [b]
  · intro a h
    have u := mask_linear_bound P a 0 (90/10000000) (by norm_num) (by norm_num)
      (fun B g => (h B g).trans (max_le (by linarith) (by positivity)))
    rw [n] at u
    norm_num at u ⊢
    exact u

/-- No probability supported on feasible masks realizes those moments. -/
theorem abstract_no_positive_extension (P : Finset ℕ) (n : P.card = 10000000) :
    let S := P.powerset.filter (fun D => D.card ≤ 201)
    ¬ ∃ μ : Finset ℕ → ℝ, (∀ B ∈ S, 0 ≤ μ B) ∧ (∑ B ∈ S, μ B) = 1 ∧
      ∀ D ∈ S, (∑ B ∈ S, if D ⊆ B then μ B else 0) = ((90:ℝ)/10000000)^D.card := by
  intro S
  let f := fun B : Finset ℕ => max ((B.card:ℝ)/100-2) 0
  rintro ⟨μ,pos,total,moment⟩
  have lower : (10:ℝ)^13 < ∑ D ∈ S, maskDelta f D * ((90:ℝ)/10000000)^D.card :=
    (abstract_threshold_obstruction P n).1
  have bound (B : Finset ℕ) (hb : B ∈ S) :
      (∑ D ∈ S, maskDelta f D * (if D ⊆ B then μ B else 0)) ≤ μ B := by
    have e : S.filter (· ⊆ B) = B.powerset := by
      ext D
      simp only [S,mem_filter,mem_powerset]
      obtain ⟨h,g⟩ := mem_filter.mp hb
      exact ⟨fun t => t.2,fun t =>
        ⟨⟨t.trans (mem_powerset.mp h),(card_le_card t).trans g⟩,t⟩⟩
    simp only [mul_ite,mul_zero,← sum_filter,e,← sum_mul,mask_interpolation]
    have c : (B.card:ℝ) ≤ 201 := by exact_mod_cast (mem_filter.mp hb).2
    exact mul_le_of_le_one_left (pos B hb) (max_le (by linarith) zero_le_one)
  apply (not_lt_of_ge (show (1:ℝ) ≤ 10^13 by norm_num))
  refine lower.trans_le ?_
  calc
    _ = ∑ D ∈ S, ∑ B ∈ S, maskDelta f D * (if D ⊆ B then μ B else 0) := by
      refine sum_congr rfl fun D h => ?_
      rw [← mul_sum,moment D h]
    _ ≤ 1 := by rw [sum_comm]; exact (sum_le_sum bound).trans_eq total

end Erdos708
