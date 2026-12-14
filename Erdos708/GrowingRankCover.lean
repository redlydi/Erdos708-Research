import Erdos708.PrimeRankCover
import Erdos708.RankWeightedSums

namespace Erdos708
open Finset Filter Real
open scoped Topology
noncomputable section

private theorem rank_label_dvd (A : Finset ℕ) (a₀ : ℕ) (u v : ℕ→ℕ)
    (split : ∀ a∈A,a=u a*v a) (i : ℕ×Bool)
    (hi : i∈compositeOccurrences A a₀ u v) :
    i.1∈A ∧ splitLabel u v i∣i.1 := by
  have a : i.1∈A := mem_of_mem_erase (mem_product.mp (mem_filter.mp hi).1).1
  refine ⟨a,?_⟩
  rw [split i.1 a]
  cases e : i.2
  · exact (by simpa [splitLabel,e] using (dvd_mul_left (v i.1) (u i.1)))
  · exact (by simpa [splitLabel,e] using (dvd_mul_right (u i.1) (v i.1)))

/-- A uniform finite conflict estimate retaining the full rank subtraction.
The factor four accommodates integer division; it does not change the
logarithmic exponent of the growing-rank theorem. -/
theorem growing_rank_weighted_row (z : ℝ) (zp : 0<z) (zl : z<1)
    (M k : ℕ) (hm : 512≤M) (hl : 4≤log (M:ℝ))
    (A : Finset ℕ) (a₀ : ℕ) (u v : ℕ→ℕ)
    (bounds : ∀ a∈A,2≤a ∧ a≤M ∧ a.primeFactorsList.length≤k)
    (split : ∀ a∈A,a=u a*v a)
    (greedy : ∀ a∈A,∀ h∈[u a,v a],∀ p,p.Prime→p∣h→h^2≤a*p)
    (i : ℕ×Bool) (hi : i∈compositeOccurrences A a₀ u v) :
    (∑ j∈(compositeOccurrences A a₀ u v).filter
      (fun j=>1<(splitLabel u v i).gcd (splitLabel u v j)),
      ((splitLabel u v i).gcd (splitLabel u v j):ℝ))*z^k*log (M:ℝ)≤
      8*(2+2*(log 4/(1-z))*exp (z*(1+log 4/log 2-log (log 2))+2/log 2))*
        (M:ℝ)*(log (M:ℝ))^z*(1+z)^k := by
  classical
  let h := splitLabel u v i
  let C := compositeOccurrences A a₀ u v
  let D := h.divisors.filter (fun t=>1<t)
  let L := log (M:ℝ)
  let K := 2+2*(log 4/(1-z))*exp (z*(1+log 4/log 2-log (log 2))+2/log 2)
  have dp : 0≤log 4/(1-z) := div_nonneg (Real.log_nonneg (by norm_num)) (sub_pos.mpr zl).le
  have kp : 0≤K := by dsimp [K]; positivity
  have lp : 0≤L := by dsimp [L]; linarith
  have mp : 0<M := by omega
  obtain ⟨ai,dv⟩ := rank_label_dvd A a₀ u v split i hi
  have hh : 1<h := (mem_filter.mp hi).2.1
  have hp : 0<h := by omega
  have hmem : h∈[u i.1,v i.1] := by cases e : i.2 <;> simp [h,splitLabel,e]
  have cube := composite_label_cube hh (mem_filter.mp hi).2.2
    (fun p pp hd=>(greedy i.1 ai h hmem p pp hd).trans
      (Nat.mul_le_mul_right p (bounds i.1 ai).2.1))
  have hRank : h.primeFactorsList.length≤k :=
    (Nat.primeFactorsList_sublist_of_dvd dv (by have := (bounds i.1 ai).1; omega)).length_le.trans
      (bounds i.1 ai).2.2
  have wp (n : ℕ) : 0≤rankWeight z n := by unfold rankWeight; split <;> positivity
  have term (t : ℕ) (ht : t∈D) :
      (t:ℝ)*((C.filter (fun j=>t∣splitLabel u v j)).card:ℝ)*z^k*L≤
        8*K*(M:ℝ)*L^z*rankWeight z t := by
    have td := (Nat.mem_divisors.mp (mem_filter.mp ht).1).1
    have gt := (mem_filter.mp ht).2
    have tp : 0<t := by omega
    have th := Nat.le_of_dvd hp td
    have t3 : t^3≤M^2 := (Nat.pow_le_pow_left th 3).trans cube
    let q := M/t
    have q8 : 8≤q := by
      apply (Nat.le_div_iff_mul_le tp).mpr
      by_contra! bad
      have strict : M^3 < (8*t)^3 := Nat.pow_lt_pow_left bad (by decide)
      have ub : (8*t)^3≤M^3 := by
        rw [mul_pow]
        exact (Nat.mul_le_mul (show (8:ℕ)^3≤M by omega) t3).trans_eq (by ring)
      omega
    have mlt : M<(q+1)*t := by
      have rem := Nat.mod_lt M tp
      have eq := Nat.mod_add_div M t
      change M<(M/t+1)*t
      rw [Nat.add_mul,one_mul,Nat.mul_comm (M/t) t]
      omega
    have m3 : M<(q+1)^3 := by
      have strict : M^3<((q+1)*t)^3 := Nat.pow_lt_pow_left mlt (by decide)
      rw [mul_pow] at strict
      have ub := Nat.mul_le_mul_left ((q+1)^3) t3
      by_contra! bad
      have lb := Nat.mul_le_mul_right (M^2) bad
      have eq : M*M^2=M^3 := by ring
      omega
    have m4 : M≤q^4 := m3.le.trans (calc
      _ ≤ (2*q)^3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8*q^3 := by ring
      _ ≤ q*q^3 := Nat.mul_le_mul_right _ q8
      _ = _ := by ring)
    have log4q : L≤4*log (q:ℝ) := by
      have hh := Real.log_le_log (show 0<(M:ℝ) by exact_mod_cast mp)
        (show (M:ℝ)≤(q:ℝ)^4 by exact_mod_cast m4)
      rw [Real.log_pow] at hh
      norm_num at hh
      exact hh
    have qlog : 1≤log (q:ℝ) := by dsimp [L] at log4q; linarith
    have logle : log (q:ℝ)≤L := Real.log_le_log
      (show 0<(q:ℝ) by exact_mod_cast (show 0<q by omega))
      (by exact_mod_cast Nat.div_le_self M t)
    have power : (log (q:ℝ))^z≤L^z :=
      Real.rpow_le_rpow (by linarith) logle zp.le
    have tr : t.primeFactorsList.length≤k :=
      (Nat.primeFactorsList_sublist_of_dvd td hp.ne').length_le.trans hRank
    have rankpow : z^k=z^(k-t.primeFactorsList.length)*rankWeight z t := by
      rw [rankWeight,if_neg tp.ne',←pow_add,Nat.sub_add_cancel tr]
    have cnt := composite_occurrence_divisible_count A M k t a₀ u v gt
      (fun a ha=>⟨by have := (bounds a ha).1; omega,(bounds a ha).2⟩) split
    have rc : ((C.filter (fun j=>t∣splitLabel u v j)).card:ℝ)≤
        2*(fewFactors (k-t.primeFactorsList.length) q:ℝ) := by exact_mod_cast cnt
    have tail := rank_few_factors_log_bound z zp zl
      (k-t.primeFactorsList.length) q (by omega) qlog
    change (fewFactors (k-t.primeFactorsList.length) q:ℝ)*
      z^(k-t.primeFactorsList.length)*log (q:ℝ)≤K*(q:ℝ)*(log (q:ℝ))^z at tail
    have tq : (t:ℝ)*(q:ℝ)≤M := by
      exact_mod_cast (Nat.mul_comm t (M/t) ▸ Nat.div_mul_le_self M t)
    calc
      _ ≤ (t:ℝ)*(2*(fewFactors (k-t.primeFactorsList.length) q:ℝ))*z^k*L := by
        gcongr
      _ = 2*(t:ℝ)*((fewFactors (k-t.primeFactorsList.length) q:ℝ)*
        z^(k-t.primeFactorsList.length))*L*rankWeight z t := by rw [rankpow]; ring
      _ ≤ 2*(t:ℝ)*((fewFactors (k-t.primeFactorsList.length) q:ℝ)*
        z^(k-t.primeFactorsList.length))*(4*log (q:ℝ))*rankWeight z t := by
        gcongr
      _ = 8*(t:ℝ)*((fewFactors (k-t.primeFactorsList.length) q:ℝ)*
        z^(k-t.primeFactorsList.length)*log (q:ℝ))*rankWeight z t := by ring
      _ ≤ 8*(t:ℝ)*(K*(q:ℝ)*(log (q:ℝ))^z)*rankWeight z t := by gcongr
      _ = 8*K*((t:ℝ)*(q:ℝ))*(log (q:ℝ))^z*rankWeight z t := by ring
      _ ≤ _ := by gcongr
  have major := gcd_row_divisor_majorant C (splitLabel u v) h hp
  have divisor : (∑ t∈D,rankWeight z t)≤(1+z)^k := calc
    _ ≤ ∑ t∈h.divisors,rankWeight z t :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun t _ _=>wp t)
    _ ≤ (1+z)^h.primeFactorsList.length := rank_weighted_divisor_bound z zp.le h hp
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hRank
  change (∑ j∈C.filter (fun j=>1<h.gcd (splitLabel u v j)),
      (h.gcd (splitLabel u v j):ℝ))*z^k*L≤8*K*(M:ℝ)*L^z*(1+z)^k
  calc
    _ ≤ (∑ t∈D,(t:ℝ)*((C.filter (fun j=>t∣splitLabel u v j)).card:ℝ))*z^k*L := by
      gcongr
    _ = ∑ t∈D,(t:ℝ)*((C.filter (fun j=>t∣splitLabel u v j)).card:ℝ)*z^k*L := by
      rw [sum_mul,sum_mul]
    _ ≤ ∑ t∈D,8*K*(M:ℝ)*L^z*rankWeight z t := sum_le_sum term
    _ = 8*K*(M:ℝ)*L^z*(∑ t∈D,rankWeight z t) := by rw [mul_sum]
    _ ≤ _ := by gcongr

end
end Erdos708
