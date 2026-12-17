import Erdos708.CappedActualRegularSecond
import Erdos708.CappedActualAssembly

namespace Erdos708
open Finset Real

/-- §9: no rare or small-rare expanded unsaturated source case.
q₂ carries the excess after the first two regular primes are identified. -/
theorem capped_unsaturated_regular_singleton_charge
    (R : Finset ℕ) (z : ℕ → ℝ) (N e : ℕ) (s' σ : ℝ)
    (ep : 0 < e) (em : e^3 ≤ N) (sp : 0 ≤ σ) (su : s' < 1)
    (pos : ∀ p ∈ R, 0 < p) (price : ∀ p ∈ R, z p ≤ 1)
    (fit : e*R.prod id ≤ N) (over : 2 < s'+R.sum z)
    (second : ∀ p ∈ R, ∀ q ∈ R, ∀ J : Finset ℕ,
      J ⊆ R → (∀ a ∈ J, a ≤ q) → p*J.prod id*q ≤ N →
      z p+J.sum z ≤ 1+σ) :
    let q₁ := R.sup id
    let q₂ := (R.erase q₁).sup id
    q₁ ∈ R ∧ q₂ ∈ R ∧ q₂ < q₁ ∧
      max (s'+R.sum z-2) 0 ≤ max (s'+z q₂-1) 0+σ ∧
      sqrt ((N:ℝ)/e) ≤ (N:ℝ)/(e*(q₂:ℝ)) ∧
      (N:ℝ)^(1/3:ℝ) ≤ (N:ℝ)/(e*(q₂:ℝ)) := by
  classical
  intro q₁ q₂
  have rn : R.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at over
    linarith only [over,su]
  have topMem (T : Finset ℕ) (tn : T.Nonempty) : T.sup id ∈ T := by
    obtain ⟨p,hp,eq⟩ := exists_mem_eq_sup T tn id
    simpa only [id_eq] using eq ▸ hp
  have q1 : q₁ ∈ R := topMem R rn
  have r2 : (R.erase q₁).Nonempty := by
    by_contra hn
    have h := add_sum_erase R z q1
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty,add_zero] at h
    linarith only [h,price q₁ q1,over,su]
  have q2e : q₂ ∈ R.erase q₁ := topMem (R.erase q₁) r2
  obtain ⟨ne,q2⟩ := mem_erase.mp q2e
  have qle : q₂ ≤ q₁ := le_sup (f := id) q2
  have qlt : q₂ < q₁ := lt_of_le_of_ne qle ne
  let J := (R.erase q₁).erase q₂
  have js : J ⊆ R := (erase_subset _ _).trans (erase_subset _ _)
  have jq : ∀ a ∈ J, a ≤ q₂ := fun a ha => le_sup (f := id) (mem_erase.mp ha).2
  have prod : R.prod id = q₁*J.prod id*q₂ := by
    rw [← mul_prod_erase R id q1,← mul_prod_erase (R.erase q₁) id q2e]
    simp only [id_eq,J]
    ring
  have loose : R.prod id ≤ N := by
    have h := Nat.mul_le_mul_right (R.prod id) (show 1 ≤ e from ep)
    simpa using h.trans fit
  have hsecond := second q₁ q1 q₂ q2 J js jq (prod ▸ loose)
  have sums : R.sum z = z q₁+J.sum z+z q₂ := by
    rw [← add_sum_erase R z q1,← add_sum_erase (R.erase q₁) z q2e]
    dsimp [J]
    ring
  have pay : max (s'+R.sum z-2) 0 ≤ max (s'+z q₂-1) 0+σ := by
    refine max_le ?_ (by positivity)
    linarith only [sums,hsecond,le_max_left (s'+z q₂-1) (0:ℝ)]
  have qsq : q₂^2 ≤ q₁*J.prod id*q₂ := by
    have j1 : 1 ≤ J.prod id := prod_pos fun p hp => pos p (js hp)
    calc
      q₂^2 ≤ q₁*q₂ := by rw [pow_two]; exact Nat.mul_le_mul_right _ qle
      _ ≤ _ := Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul_left q₁ j1)
  have ec : (0:ℝ) < e := Nat.cast_pos.mpr ep
  have qc : (0:ℝ) < q₂ := Nat.cast_pos.mpr (pos q₂ q2)
  have Nc : (0:ℝ) < N := Nat.cast_pos.mpr ((pow_pos ep _).trans_le em)
  have qle' : (q₂:ℝ) ≤ sqrt ((N:ℝ)/e) := by
    apply le_sqrt_of_sq_le
    apply (le_div_iff₀ ec).mpr
    exact_mod_cast (show q₂^2*e ≤ N by
      rw [mul_comm]
      rw [← prod] at qsq
      exact (Nat.mul_le_mul_left e qsq).trans fit)
  have hS : sqrt ((N:ℝ)/e) ≤ (N:ℝ)/(e*(q₂:ℝ)) := by
    apply (le_div_iff₀ (mul_pos ec qc)).mpr
    have z := mul_le_mul_of_nonneg_left qle' (show 0 ≤ sqrt ((N:ℝ)/e)*(e:ℝ) by positivity)
    have eq : sqrt ((N:ℝ)/e)*e*sqrt ((N:ℝ)/e) = N := by
      rw [mul_comm (sqrt ((N:ℝ)/e)) (e:ℝ),mul_assoc,mul_self_sqrt (by positivity)]
      field_simp [ec.ne']
    rw [eq] at z
    simpa [mul_assoc] using z
  have eN : (e:ℝ) ≤ (N:ℝ)^(1/3:ℝ) := by
    have ee : (e:ℝ)^3 ≤ N := by exact_mod_cast em
    have zz := rpow_le_rpow (pow_nonneg ec.le 3) ee (by norm_num : (0:ℝ)≤1/3)
    rwa [← rpow_natCast,← rpow_mul ec.le,show ((3:ℕ):ℝ)*(1/3)=1 by norm_num,rpow_one] at zz
  have cubic : (N:ℝ)^(1/3:ℝ) ≤ sqrt ((N:ℝ)/e) := by
    apply le_sqrt_of_sq_le
    apply (le_div_iff₀ ec).mpr
    calc
      _ ≤ ((N:ℝ)^(1/3:ℝ))^2*(N:ℝ)^(1/3:ℝ) :=
        mul_le_mul_of_nonneg_left eN (by positivity)
      _ = _ := by
        rw [← rpow_natCast,← rpow_mul Nc.le,← rpow_add Nc,
          show (1/3:ℝ)*((2:ℕ):ℝ)+1/3 = 1 by norm_num,rpow_one]
  exact ⟨q1,q2,qlt,pay,hS,cubic.trans hS⟩

end Erdos708
