import Erdos708.AnalyticFiniteInputs
import Erdos708.DenseAndRarePayments

namespace Erdos708
open Finset
noncomputable section

/-- §8: actual assigned source multiplicity for a first-rare or no-rare
unsaturated profile; all regular labels fit its single actual hinge. -/
theorem slow_boundary_label_payment (A Q R : Finset ℕ) (s M h e U : ℕ)
    (ell : ℝ) (w resource : ℕ → ℝ) (label : ℕ → ℕ)
    (hp : 0 < h) (ep : 0 < e) (hu : 2 ≤ U) (vl : 20 ≤ Real.log (U:ℝ))
    (el : 21 ≤ ell) (wn : ∀ q ∈ Q, 0 ≤ w q)
    (src : A ⊆ window 0 M)
    (assigned : ∀ a ∈ A, label a ∈ Q ∧ h*(e*label a) ∣ a ∧
      ∀ p ∈ primesTo U, ¬p ∣ a/h)
    (free : ∀ q ∈ Q, ∀ p ∈ primesTo U, ¬p ∣ e*q)
    (length : ∀ q ∈ Q, Real.exp (200*ell*Real.log (U:ℝ)) ≤ (M:ℝ)/↑(h*(e*q)))
    (avoid : ∀ q ∈ Q, ∀ r ∈ R,
      r.Prime ∧ U < r ∧ ¬r ∣ h*(e*q) ∧ (r:ℝ) ≤ ((M:ℝ)/↑(h*(e*q)))/U) :
    let I := ((window s M).filter (fun b => h*e ∣ b ∧
      ∀ p ∈ primesTo U, ¬p ∣ b/h)).filter (fun b => ∀ r ∈ R, ¬r ∣ b)
    let C := Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
    let ε := 5*Real.exp (9/10)*Real.exp (-90*ell) + 72*C*reciprocalMass R
    ε ≤ 1/2 →
    (∀ b ∈ I, (Q.filter (· ∣ b)).sum w ≤ resource b) →
    (∑ a ∈ A, w (label a)) ≤ (1+4*ε)*(∑ b ∈ I, resource b) := by
  classical
  intro I C ε small load
  let J := fun q : ℕ => ((window s M).filter (fun b =>
      h*(e*q) ∣ b ∧ ∀ p ∈ primesTo U, ¬p ∣ b/h)).filter
        (fun b => ∀ r ∈ R, ¬r ∣ b)
  have factor : 0 ≤ 1+4*ε := by
    have mass : 0 ≤ reciprocalMass R := sum_nonneg fun _ _ => by positivity
    dsimp [ε,C]
    positivity
  have counts (q : ℕ) (hq : q ∈ Q) :
      ((A.filter (fun a => label a=q)).card:ℝ) ≤ (1+4*ε)*(J q).card := by
    have qp : 0 < e*q := by
      by_contra! no
      have zero : e*q=0 := by omega
      have p2 : 2 ∈ primesTo U := mem_filter.mpr
        ⟨mem_range.mpr (by omega),Nat.prime_two⟩
      exact free q hq 2 p2 (zero ▸ dvd_zero 2)
    have sub : A.filter (fun a => label a=q) ⊆
        (window 0 M).filter (fun a => h*(e*q) ∣ a ∧
          ∀ p ∈ primesTo U, ¬p ∣ a/h) := by
      intro a ha
      obtain ⟨aa,eq⟩ := mem_filter.mp ha
      obtain ⟨_,ad,clean⟩ := assigned a aa
      exact mem_filter.mpr ⟨src aa,eq ▸ ad,clean⟩
    have transfer := slow_forbidden_bank_transfer s M h (e*q) U ell R hp qp
      (free q hq) hu vl el (length q hq) (avoid q hq) small
    exact (Nat.cast_le.mpr (card_le_card sub)).trans transfer
  have source : (∑ a ∈ A, w (label a)) =
      ∑ q ∈ Q, ((A.filter (fun a => label a=q)).card:ℝ)*w q := by
    calc
      _ = ∑ a ∈ A, ∑ q ∈ Q, if label a=q then w q else 0 := by
        apply sum_congr rfl
        intro a ha
        rw [sum_eq_single (label a)]
        · simp
        · intro q hq ne
          simp [Ne.symm ne]
        · intro no
          exact (no (assigned a ha).1).elim
      _ = ∑ q ∈ Q, ∑ a ∈ A, if label a=q then w q else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro q _
        rw [← sum_filter]
        simp [nsmul_eq_mul]
  have target : (∑ q ∈ Q, ((J q).card:ℝ)*w q) ≤
      ∑ b ∈ I, resource b := by
    have sub (q : ℕ) : J q ⊆ I.filter (fun b => q ∣ b) := by
      intro b hb
      obtain ⟨raw,forbid⟩ := mem_filter.mp hb
      obtain ⟨bw,dvd,clean⟩ := mem_filter.mp raw
      have d1 : h*e ∣ b := (show h*e ∣ h*(e*q) by
        rw [← Nat.mul_assoc]; exact dvd_mul_right _ _).trans dvd
      have d2 : q ∣ b := (dvd_mul_left q e).trans ((dvd_mul_left _ h).trans dvd)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨bw,d1,clean⟩,forbid⟩,d2⟩
    calc
      _ ≤ ∑ q ∈ Q, ((I.filter (fun b => q ∣ b)).card:ℝ)*w q := by
        apply sum_le_sum
        intro q hq
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (sub q))) (wn q hq)
      _ = ∑ b ∈ I, ∑ q ∈ Q.filter (· ∣ b), w q := by
        calc
          _ = ∑ q ∈ Q, ∑ b ∈ I, if q ∣ b then w q else 0 := by
            apply sum_congr rfl
            intro q _
            rw [← sum_filter, sum_const, nsmul_eq_mul]
          _ = ∑ b ∈ I, ∑ q ∈ Q, if q ∣ b then w q else 0 := sum_comm
          _ = _ := by simp_rw [sum_filter]
      _ ≤ _ := sum_le_sum load
  change (∑ a ∈ A, w (label a)) ≤ _
  rw [source]
  calc
    _ ≤ ∑ q ∈ Q, (1+4*ε)*(J q).card*w q :=
      sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (counts q hq) (wn q hq)
    _ = (1+4*ε)*(∑ q ∈ Q, ((J q).card:ℝ)*w q) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro q _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left target factor


/-- §8: unsaturated expanded first-rare and no-rare label payments. -/
theorem slow_unsaturated_boundary_payment (A Q R : Finset ℕ) (s M h e U : ℕ)
    (ell c : ℝ) (z Y : ℕ → ℝ) (label : ℕ → ℕ)
    (hp : 0 < h) (ep : 0 < e) (hu : 2 ≤ U) (vl : 20 ≤ Real.log (U:ℝ))
    (el : 21 ≤ ell) (cn : 0 ≤ c) (cu : c ≤ 1) (zn : ∀ q ∈ Q, 0 ≤ z q)
    (src : A ⊆ window 0 M)
    (assigned : ∀ a ∈ A, label a ∈ Q ∧ h*(e*label a) ∣ a ∧
      ∀ p ∈ primesTo U, ¬p ∣ a/h)
    (free : ∀ q ∈ Q, ∀ p ∈ primesTo U, ¬p ∣ e*q)
    (length : ∀ q ∈ Q, Real.exp (200*ell*Real.log (U:ℝ)) ≤ (M:ℝ)/↑(h*(e*q)))
    (avoid : ∀ q ∈ Q, ∀ r ∈ R,
      r.Prime ∧ U < r ∧ ¬r ∣ h*(e*q) ∧ (r:ℝ) ≤ ((M:ℝ)/↑(h*(e*q)))/U) :
    let I := ((window s M).filter (fun b => h*e ∣ b ∧
      ∀ p ∈ primesTo U, ¬p ∣ b/h)).filter (fun b => ∀ r ∈ R, ¬r ∣ b)
    let C := Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
    let ε := 5*Real.exp (9/10)*Real.exp (-90*ell) + 72*C*reciprocalMass R
    ε ≤ 1/2 →
    (∀ b ∈ I, c+(Q.filter (· ∣ b)).sum z ≤ Y b) →
    (∑ a ∈ A, max (c+z (label a)-1) 0) ≤
      (1+4*ε)*(∑ b ∈ I, max (Y b-1) 0) := by
  classical
  intro I C ε small load
  apply slow_boundary_label_payment A Q R s M h e U ell
    (fun q => max (c+z q-1) 0) (fun b => max (Y b-1) 0) label hp ep hu vl el
    (fun _ _ => le_max_right _ _) src assigned free length avoid small
  intro b hb
  have pay := rare_hinge_sum (Q.filter (· ∣ b)) z (1-c) (by linarith)
    (fun q hq => zn q (mem_filter.mp hq).1)
  have eq : (∑ q ∈ Q.filter (· ∣ b), max (c+z q-1) 0) =
      ∑ q ∈ Q.filter (· ∣ b), max (z q-(1-c)) 0 := by
    apply sum_congr rfl
    intro q _
    congr 1 <;> ring
  rw [eq]
  exact pay.trans (max_le_max (by linarith [load b hb]) le_rfl)

/-- §8: large rare labels consume only the actual hinge increment. -/
theorem slow_large_rare_increment_payment (A Q : Finset ℕ) (s M h U : ℕ)
    (ell c : ℝ) (z Y₀ Y : ℕ → ℝ) (label : ℕ → ℕ)
    (hp : 0 < h) (hu : 2 ≤ U) (vl : 20 ≤ Real.log (U:ℝ))
    (el : 21 ≤ ell) (cn : 0 ≤ c) (cu : c ≤ 1) (zn : ∀ q ∈ Q, 0 ≤ z q)
    (src : A ⊆ window 0 M)
    (assigned : ∀ a ∈ A, label a ∈ Q ∧ h*label a ∣ a ∧
      ∀ p ∈ primesTo U, ¬p ∣ a/h)
    (free : ∀ q ∈ Q, ∀ p ∈ primesTo U, ¬p ∣ q)
    (length : ∀ q ∈ Q, Real.exp (200*ell*Real.log (U:ℝ)) ≤ (M:ℝ)/↑(h*q)) :
    let I := (window s M).filter (fun b => h ∣ b ∧ ∀ p ∈ primesTo U, ¬p ∣ b/h)
    let ε := 5*Real.exp (9/10)*Real.exp (-90*ell)
    ε ≤ 1/2 →
    (∀ b ∈ I, c ≤ Y₀ b ∧ Y₀ b+(Q.filter (· ∣ b)).sum z ≤ Y b) →
    (∑ a ∈ A, max (c+z (label a)-1) 0) ≤
      (1+4*ε)*(∑ b ∈ I, (max (Y b-1) 0-max (Y₀ b-1) 0)) := by
  classical
  intro I ε small load
  have e := slow_boundary_label_payment A Q ∅ s M h 1 U ell
    (fun q => max (c+z q-1) 0) (fun b => max (Y b-1) 0-max (Y₀ b-1) 0)
    label hp (by decide) hu vl el (fun _ _ => le_max_right _ _) src
    (by simpa only [one_mul] using assigned)
    (by simpa only [one_mul] using free)
    (by simpa only [one_mul] using length)
    (by simp)
  have es : 5*Real.exp (9/10)*Real.exp (-90*ell) +
      72*Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)*reciprocalMass ∅ ≤ 1/2 := by
    simpa [reciprocalMass] using small
  have pay := e es (by
    intro b hb
    have bi : b ∈ I := by simpa [I] using hb
    have r := rare_increment_payment (Q.filter (· ∣ b)) z c (Y₀ b) (Y b-Y₀ b)
      cn cu (load b bi).1 (fun q hq => zn q (mem_filter.mp hq).1)
      (by linarith [(load b bi).2])
    have eq : (∑ q ∈ Q.filter (· ∣ b), max (c+z q-1) 0) =
        ∑ q ∈ Q.filter (· ∣ b), max (z q-(1-c)) 0 := by
      apply sum_congr rfl
      intro q _
      congr 1 <;> ring
    rw [eq]
    convert r using 1 <;> ring)
  simpa [I,ε,reciprocalMass] using pay

end
end Erdos708
