import Erdos708.RareRepeatPlacement
import Erdos708.DivisorGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Erdos708
open Finset

/-- Corollary 4.2, uniformly in the source, the split and the window shift.
The divisor estimate is supplied by the checked integer-power bound. -/
theorem tau_le_rare_repeat_power_saving (δ : ℝ) (dp : 0<δ) :
    ∃ N : ℕ, ∀ (A : Finset ℕ) (s M a₀ : ℕ) (u v : ℕ→ℕ),
      N≤M → a₀∈A → (∀ a∈A,2≤a ∧ a≤M) →
      (∀ a∈A,a=u a*v a) →
      (∀ a∈A,∀ h∈[u a,v a],∀ p,p.Prime→p∣h→h^2≤a*p) →
      (∀ h : ℕ,(h:ℝ)*((compositeOccurrences A a₀ u v).filter
        (fun i=>splitLabel u v i=h)).card≤(M:ℝ)^(1-δ)) →
      tau A (window s M) ≤ 2*A.card-1 := by
  let ε : ℝ := δ/4
  have ep : 0<ε := by dsimp [ε]; positivity
  obtain ⟨k,hk⟩ := exists_nat_ge ((2:ℝ)/ε)
  have kb : 2≤ε*k := by
    simpa [mul_comm] using (div_le_iff₀ ep).mp hk
  have kp : 0<k := by
    by_contra h
    have e : k=0 := by omega
    norm_num [e] at kb
  let D := (k^k)^(2^k)
  let c : ℝ := 64*(1+1/ε)
  have cp : 0<c := by dsimp [c]; positivity
  obtain ⟨Q,hQ⟩ := exists_nat_ge (c^ε⁻¹)
  let N := max 64 (max D Q)
  refine ⟨N,?_⟩
  intro A s M a₀ u v nm ha₀ bounds split greedy mult
  have m64 : 64≤M := (le_max_left _ _).trans nm
  have m1 : (1:ℝ)≤M := by exact_mod_cast (show 1≤M by omega)
  have mp : (0:ℝ)<M := by linarith
  let t : ℝ := (M:ℝ)^ε
  let K : ℝ := (M:ℝ)^(1-δ)
  have tp : 0<t := Real.rpow_pos_of_pos mp _
  have t1 : 1≤t := Real.one_le_rpow m1 ep.le
  have kn : 0≤K := Real.rpow_nonneg mp.le _
  have qM : (Q:ℝ)≤M := by exact_mod_cast
    ((le_max_right D Q).trans (le_max_right 64 _)).trans nm
  have ct : c≤t := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg cp.le ε⁻¹) (hQ.trans qM) ep.le
    rwa [Real.rpow_inv_rpow cp.le ep.ne'] at h
  have dM : D≤M := ((le_max_left D Q).trans (le_max_right 64 _)).trans nm
  have divisor (h : ℕ) (hp : 0<h) (hm : h≤M) : (h.divisors.card:ℝ)≤t := by
    have p : h.divisors.card^k ≤ M^2 := by
      calc
        _ ≤ D*h := divisor_count_power_bound h k hp kp
        _ ≤ M*M := Nat.mul_le_mul dM hm
        _ = _ := by ring
    have pr : (h.divisors.card:ℝ)^k ≤ (M:ℝ)^2 := by exact_mod_cast p
    have power : (M:ℝ)^2≤t^k := by
      dsimp [t]
      rw [← Real.rpow_natCast (M:ℝ) 2, ← Real.rpow_natCast ((M:ℝ)^ε) k,
        ← Real.rpow_mul mp.le]
      exact Real.rpow_le_rpow_of_exponent_le m1 (by simpa using kb)
    apply le_of_not_gt
    intro ht
    exact (not_lt_of_ge (pr.trans power)) (pow_lt_pow_left₀ ht tp.le kp.ne')
  have logbound : Real.log M≤t/ε := by
    apply (le_div_iff₀ ep).mpr
    have h := Real.log_le_sub_one_of_pos tp
    change Real.log ((M:ℝ)^ε)≤t-1 at h
    rw [Real.log_rpow mp] at h
    linarith only [h,show Real.log M*ε=ε*Real.log M by ring]
  have lognonneg : 0≤Real.log M := Real.log_nonneg m1
  have logb : 1+Real.log M≤(1+1/ε)*t := by
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    linarith only [t1,logbound]
  have logbig : 64*(1+Real.log M)≤t*t := by
    have h := mul_le_mul_of_nonneg_left logb (by norm_num : (0:ℝ)≤64)
    have h' := mul_le_mul_of_nonneg_right ct tp.le
    dsimp [c] at h'
    nlinarith only [h,h']
  have prod : K*t*(t*t)≤(M:ℝ) := by
    calc
      _ = (M:ℝ)^(1-δ+ε+(ε+ε)) := by
        dsimp [K,t]
        rw [← Real.rpow_add mp,← Real.rpow_add mp,← Real.rpow_add mp]
      _ ≤ (M:ℝ)^((1:ℝ)) := Real.rpow_le_rpow_of_exponent_le m1
        (by dsimp [ε]; linarith)
      _ = _ := Real.rpow_one _
  apply tau_le_rare_repeat_split A s M a₀ u v K ha₀ m64 kn bounds split greedy mult
  intro i hi
  let h := splitLabel u v i
  have data := mem_filter.mp hi
  have ha : i.1∈A := mem_of_mem_erase (mem_product.mp data.1).1
  have hp : 0<h := lt_trans Nat.zero_lt_one data.2.1
  have hd : h∣i.1 := by
    cases e : i.2
    · simpa [h,splitLabel,e,split i.1 ha] using dvd_mul_left (v i.1) (u i.1)
    · simpa [h,splitLabel,e,split i.1 ha] using dvd_mul_right (u i.1) (v i.1)
  have hm := (Nat.le_of_dvd (by have := (bounds i.1 ha).1; omega : 0<i.1) hd).trans (bounds i.1 ha).2
  have d := divisor h hp hm
  have h1 := mul_le_mul_of_nonneg_left d kn
  have h2 := mul_le_mul h1 logbig (by positivity : 0≤64*(1+Real.log M))
    (mul_nonneg kn tp.le)
  change K*(h.divisors.card:ℝ)*(1+Real.log M)≤(M:ℝ)/64
  linarith only [show 64*(K*(h.divisors.card:ℝ)*(1+Real.log M)) ≤ (M:ℝ) by
    calc
      _ = (K*(h.divisors.card:ℝ))*(64*(1+Real.log M)) := by ring
      _ ≤ K*t*(t*t) := h2
      _ ≤ _ := prod]

end Erdos708
