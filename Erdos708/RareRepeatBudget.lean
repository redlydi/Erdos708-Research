import Erdos708.MultipleCounts
import Erdos708.DivisorGrowth
import Mathlib.NumberTheory.Harmonic.Bounds

namespace Erdos708
open Finset

/-- The full multiplicity-weighted gcd sum used in (4.3), with no
restriction on the total number of prime factors. -/
theorem rare_repeat_gcd_budget {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (label : ι → ℕ) (M z : ℕ) (K : ℝ)
    (mp : 0<M) (zp : 0<z) (kn : 0≤K)
    (bounds : ∀ i∈S,0<label i ∧ label i≤M)
    (mult : ∀ h : ℕ,(h:ℝ)*(S.filter (fun i=>label i=h)).card≤K) :
    (∑ i∈S.filter (fun i=>1<z.gcd (label i)),(z.gcd (label i):ℝ))≤
      K*(z.divisors.card:ℝ)*(1+Real.log M) := by
  classical
  let D := z.divisors.filter (fun t=>1<t)
  let R := S.filter (fun i=>1<z.gcd (label i))
  have oneTerm (t : ℕ) (ht : t∈D) :
      (t:ℝ)*((S.filter (fun i=>t∣label i)).card:ℝ)≤K*(1+Real.log M) := by
    have tp : 0<t := by have := (mem_filter.mp ht).2; omega
    let V := S.filter (fun i=>t∣label i)
    let Q := Icc 1 M
    have maps (i : ι) (hi : i∈V) : label i/t∈Q := by
      obtain ⟨hs,hd⟩ := mem_filter.mp hi
      have pos := (bounds i hs).1
      have mul := Nat.div_mul_cancel hd
      apply mem_Icc.mpr
      constructor
      · by_contra h
        have e : label i/t=0 := by omega
        rw [e,zero_mul] at mul
        omega
      · exact (Nat.div_le_self _ _).trans (bounds i hs).2
    have part := sum_fiberwise_of_maps_to (s:=V) (t:=Q)
      (g:=fun i=>label i/t) maps (fun _=>(1:ℕ))
    simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at part
    change (∑ m∈Q,(V.filter (fun i=>label i/t=m)).card)=V.card at part
    have pr : (∑ m∈Q,((V.filter (fun i=>label i/t=m)).card:ℝ))=V.card := by exact_mod_cast part
    have term (m : ℕ) (hm : m∈Q) :
        (t:ℝ)*((V.filter (fun i=>label i/t=m)).card:ℝ)≤K/(m:ℝ) := by
      have mpos : 0<m := (mem_Icc.mp hm).1
      have inc : V.filter (fun i=>label i/t=m)⊆S.filter (fun i=>label i=t*m) := by
        intro i hi
        obtain ⟨hv,eq⟩ := mem_filter.mp hi
        obtain ⟨hs,hd⟩ := mem_filter.mp hv
        refine mem_filter.mpr ⟨hs,?_⟩
        have e := Nat.div_mul_cancel hd
        rw [eq,Nat.mul_comm] at e
        exact e.symm
      have c : ((V.filter (fun i=>label i/t=m)).card:ℝ)≤
          (S.filter (fun i=>label i=t*m)).card := by exact_mod_cast card_le_card inc
      apply (le_div_iff₀ (by exact_mod_cast mpos : 0<(m:ℝ))).mpr
      calc
        _ = ((t*m:ℕ):ℝ)*((V.filter (fun i=>label i/t=m)).card:ℝ) := by push_cast; ring
        _ ≤ ((t*m:ℕ):ℝ)*((S.filter (fun i=>label i=t*m)).card:ℝ) :=
          mul_le_mul_of_nonneg_left c (Nat.cast_nonneg _)
        _ ≤ K := mult _
    have har : (∑ m∈Q,(m:ℝ)⁻¹)≤1+Real.log M := by
      simpa only [Q,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
        harmonic_le_one_add_log M
    change (t:ℝ)*(V.card:ℝ)≤_
    rw [← pr,mul_sum]
    calc
      _ ≤ ∑ m∈Q,K/(m:ℝ) := sum_le_sum term
      _ = K*(∑ m∈Q,(m:ℝ)⁻¹) := by simp [div_eq_mul_inv,mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left har kn
  have each (i : ι) (hi : i∈R) :
      (z.gcd (label i):ℝ)≤∑ t∈D,if t∣label i then (t:ℝ) else 0 := by
    have gp := (mem_filter.mp hi).2
    have mem : z.gcd (label i)∈D := mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,zp.ne'⟩,gp⟩
    have gdiv := Nat.gcd_dvd_right z (label i)
    have h := single_le_sum (f:=fun t=>if t∣label i then (t:ℝ) else 0)
      (fun t ht=>by split <;> positivity) mem
    simpa [gdiv] using h
  have hlog : 0≤1+Real.log (M:ℝ) := by
    have l := Real.log_nonneg (by exact_mod_cast mp : (1:ℝ)≤M)
    linarith
  change (∑ i∈R,(z.gcd (label i):ℝ))≤_
  calc
    _ ≤ ∑ i∈R,∑ t∈D,if t∣label i then (t:ℝ) else 0 := sum_le_sum each
    _ ≤ ∑ i∈S,∑ t∈D,if t∣label i then (t:ℝ) else 0 := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro i hi _
      exact sum_nonneg (fun t ht=>by split <;> positivity)
    _ = ∑ t∈D,(t:ℝ)*((S.filter (fun i=>t∣label i)).card:ℝ) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro t ht
      rw [← sum_filter]
      simp [mul_comm]
    _ ≤ ∑ _∈D,K*(1+Real.log M) := sum_le_sum oneTerm
    _ = (D.card:ℝ)*(K*(1+Real.log M)) := by simp
    _ ≤ _ := by
      have le : (D.card:ℝ)≤z.divisors.card := by exact_mod_cast card_filter_le _ _
      calc
        _ ≤ (z.divisors.card:ℝ)*(K*(1+Real.log M)) :=
          mul_le_mul_of_nonneg_right le (mul_nonneg kn hlog)
        _ = _ := by ring

end Erdos708
