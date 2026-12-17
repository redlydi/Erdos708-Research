import Erdos708.ValuationMoments

namespace Erdos708
open Finset

def saturationLoad (Q : Finset ℕ) (b : ℕ) : ℝ :=
  ∑ q ∈ Q, if q ∣ b then 1 else 0

/-- The loss from an arbitrary subfamily T with impossible off-diagonal
products is retained. Taking T empty gives the diagonal correction alone. -/
theorem canonical_saturation_second_moment (M : ℕ) (mp : 0 < M) (Q T : Finset ℕ)
    (sub : T ⊆ Q) (pos : ∀ q ∈ Q, 0 < q)
    (cop : ∀ q ∈ Q, ∀ r ∈ Q, q ≠ r → Nat.Coprime q r)
    (large : ∀ q ∈ T, ∀ r ∈ T, q ≠ r → M < q*r) :
    let S := ∑ q ∈ Q, (1 : ℝ)/q
    (∑ b ∈ window 0 M, (saturationLoad Q b)^2)/(M : ℝ) ≤
      S+S^2-(∑ q ∈ T, (1 : ℝ)/q)^2-∑ q ∈ Q \ T, ((1 : ℝ)/q)^2 := by
  classical
  let V := window 0 M
  let x := fun q : ℕ => (1 : ℝ)/q
  let v := fun q => if q ∈ T then x q else 0
  let a := fun q => if q ∉ T then (x q)^2 else 0
  let hit := fun q b : ℕ => if q ∣ b then (1 : ℝ) else 0
  have each (q : ℕ) (hq : q ∈ Q) (r : ℕ) (hr : r ∈ Q) :
      (∑ b ∈ V, hit q b * hit r b)/(M : ℝ) ≤
        x q*x r-v q*v r+(if q = r then x q-a q else 0) := by
    by_cases e : q = r
    · subst r
      have eq (b : ℕ) : hit q b * hit q b = hit q b := by by_cases h : q ∣ b <;> simp [hit,h]
      simp_rw [eq]
      have u : (∑ b ∈ V, hit q b)/(M : ℝ) ≤ x q := by
        dsimp [hit]
        rw [sum_boole]
        exact (canonical_multiple_density M q mp (pos q hq)).2
      refine u.trans_eq ?_
      by_cases t : q ∈ T <;> simp [a,v,t]
      ring
    have c := cop q hq r hr e
    have eq (b : ℕ) : hit q b * hit r b = hit (q*r) b := by
      have iff : q*r ∣ b ↔ q ∣ b ∧ r ∣ b :=
        ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
          fun h => c.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      by_cases l : q ∣ b <;> by_cases k : r ∣ b <;> simp [hit,iff,l,k]
    simp_rw [eq]
    have pr := Nat.mul_pos (pos q hq) (pos r hr)
    have u : (∑ b ∈ V, hit (q*r) b)/(M : ℝ) ≤ x q*x r := by
      dsimp [hit]
      rw [sum_boole]
      simpa [x,countLevel,V,div_eq_mul_inv,mul_comm] using
        (canonical_multiple_density M (q*r) mp pr).2
    by_cases qt : q ∈ T
    · by_cases rt : r ∈ T
      · have zero (b : ℕ) (hb : b ∈ V) : hit (q*r) b = 0 := by
          have bh : 0 < b ∧ b ≤ M := by simpa [V,window] using hb
          exact if_neg fun dv => not_le_of_gt (large q qt r rt e) ((Nat.le_of_dvd bh.1 dv).trans bh.2)
        simp [sum_eq_zero zero,v,qt,rt,e]
      · simpa [v,rt,e] using u
    · simpa [v,qt,e] using u
  have h := sum_le_sum fun q hq => sum_le_sum (each q hq)
  have ev : ∑ q ∈ Q, v q = ∑ q ∈ T, x q := by
    simp [v,sum_ite_mem,inter_eq_right.mpr sub]
  have ea : ∑ q ∈ Q, a q = ∑ q ∈ Q \ T, (x q)^2 := by
    dsimp [a]
    rw [← sum_filter,show Q.filter (fun q => q ∉ T) = Q \ T by ext; simp]
  have diag (q : ℕ) (hq : q ∈ Q) :
      (∑ r ∈ Q, if q = r then x q-a q else 0) = x q-a q := by simp [hq]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at h
  rw [sum_congr rfl diag,← sum_mul,← sum_mul,ev,sum_sub_distrib,ea] at h
  refine le_trans ?_ (h.trans_eq (by dsimp [x]; ring))
  apply le_of_eq
  simp only [saturationLoad,pow_two,sum_mul_sum,div_eq_mul_inv,sum_mul,mul_sum,hit,V]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [sum_comm]
  simp only [mul_comm]


/-- Quantitative form of the rigidity step. For t near one and S near
one, all three nonnegative terms on the left must be small. -/
theorem saturation_rigidity (M : ℕ) (mp : 0 < M) (Q T A : Finset ℕ)
    (sub : T ⊆ Q) (pos : ∀ q ∈ Q, 0 < q)
    (cop : ∀ q ∈ Q, ∀ r ∈ Q, q ≠ r → Nat.Coprime q r)
    (large : ∀ q ∈ T, ∀ r ∈ T, q ≠ r → M < q*r)
    (bank : A ⊆ window 0 M) (half : 2*A.card ≤ M)
    (t : ℝ) (ht : 0 ≤ t)
    (sat : ∀ q ∈ Q, t*(countLevel (window 0 M) q : ℝ) ≤ countLevel A q) :
    let S := ∑ q ∈ Q, (1 : ℝ)/q
    (∑ b ∈ window 0 M, (saturationLoad Q b - if b ∈ A then 2 else 0)^2)/(M : ℝ)
      + (∑ q ∈ T, (1 : ℝ)/q)^2 + (∑ q ∈ Q \ T, ((1 : ℝ)/q)^2) ≤
      S+S^2-4*t*(S-Q.card/(M : ℝ))+2 := by
  classical
  have mr : (0 : ℝ) < M := by exact_mod_cast mp
  have low (q : ℕ) (hq : q ∈ Q) :
      t*(1/(q : ℝ)-1/(M : ℝ)) ≤ (countLevel A q : ℝ)/M := by
    refine (mul_le_mul_of_nonneg_left (canonical_multiple_density M q mp (pos q hq)).1 ht).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (sat q hq) mr.le
  have first := sum_le_sum low
  simp only [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,div_eq_mul_inv,← sum_mul] at first
  have second := canonical_saturation_second_moment M mp Q T sub pos cop large
  have eq : (∑ b ∈ window 0 M, (saturationLoad Q b - if b ∈ A then 2 else 0)^2) =
      (∑ b ∈ window 0 M, (saturationLoad Q b)^2) -
        4*(∑ q ∈ Q, (countLevel A q : ℝ))+4*A.card := by
    have pt (b : ℕ) : (saturationLoad Q b - if b ∈ A then 2 else 0)^2 =
        (saturationLoad Q b)^2 - 4*(if b ∈ A then saturationLoad Q b else 0) +
          4*(if b ∈ A then 1 else 0) := by
      by_cases h : b ∈ A <;> simp [h]
      ring
    have count : ∑ b ∈ A, saturationLoad Q b = ∑ q ∈ Q, (countLevel A q : ℝ) := by
      unfold saturationLoad
      rw [sum_comm]
      simp [sum_boole,countLevel]
    simp_rw [pt]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_ite_mem,
      inter_eq_right.mpr bank,count,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr bank]
  have ha : (2 : ℝ)*A.card/M ≤ 1 := (div_le_one mr).mpr (by exact_mod_cast half)
  rw [eq]
  simp only [div_eq_mul_inv,one_mul] at second ha ⊢
  linarith only [first,second,ha]

end Erdos708
