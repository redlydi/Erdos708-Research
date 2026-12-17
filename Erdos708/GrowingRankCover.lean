import Erdos708.PrimeRankCover
import Erdos708.RankWeightedSums
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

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
        gcongr <;> exact wp t
      _ = 8*(t:ℝ)*((fewFactors (k-t.primeFactorsList.length) q:ℝ)*
        z^(k-t.primeFactorsList.length)*log (q:ℝ))*rankWeight z t := by ring
      _ ≤ 8*(t:ℝ)*(K*(q:ℝ)*(log (q:ℝ))^z)*rankWeight z t := by gcongr <;> exact wp t
      _ = 8*K*((t:ℝ)*(q:ℝ))*(log (q:ℝ))^z*rankWeight z t := by ring
      _ ≤ _ := by gcongr <;> exact wp t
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

/-- The logarithmic exponent is negative throughout the claimed
parameter range. The threshold is uniform in the source and rank. -/
theorem growing_rank_gcd_row_budget (z c : ℝ) (zp : 0<z) (zl : z<1)
    (crit : c*log (1+1/z)<1-z) :
    ∀ᶠ M : ℕ in atTop, ∀ (k : ℕ), (k:ℝ)≤c*log (log (M:ℝ)) →
      ∀ (A : Finset ℕ) (a₀ : ℕ) (u v : ℕ→ℕ),
      (∀ a∈A,2≤a ∧ a≤M ∧ a.primeFactorsList.length≤k) →
      (∀ a∈A,a=u a*v a) →
      (∀ a∈A,∀ h∈[u a,v a],∀ p,p.Prime→p∣h→h^2≤a*p) →
      ∀ i∈compositeOccurrences A a₀ u v,
        (∑ j∈(compositeOccurrences A a₀ u v).filter
          (fun j=>1<(splitLabel u v i).gcd (splitLabel u v j)),
          ((splitLabel u v i).gcd (splitLabel u v j):ℝ))≤(M:ℝ)/64 := by
  let b := 1+1/z
  let E := z-1+c*log b
  let K := 2+2*(log 4/(1-z))*exp (z*(1+log 4/log 2-log (log 2))+2/log 2)
  have dp : 0≤log 4/(1-z) := div_nonneg (Real.log_nonneg (by norm_num)) (sub_pos.mpr zl).le
  have kp : 0<K := by
    dsimp [K]
    have h := mul_nonneg (mul_nonneg (show (0:ℝ)≤2 by norm_num) dp)
      (Real.exp_pos (z*(1+log 4/log 2-log (log 2))+2/log 2)).le
    linarith only [h]
  have b1 : 1<b := by
    dsimp [b]
    have h := div_pos (show (0:ℝ)<1 by norm_num) zp
    linarith
  have bp : 0<b := by linarith
  have ep : E<0 := by dsimp [E,b]; linarith only [crit]
  have bz : b*z=1+z := by dsimp [b]; field_simp [zp.ne'] <;> ring
  have ltTop : Tendsto (fun M : ℕ=>log (M:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have van : Tendsto (fun M : ℕ=>(log (M:ℝ))^E) atTop (𝓝 0) := by
    have h := (_root_.tendsto_rpow_neg_atTop (show 0< -E by linarith)).comp ltTop
    simpa only [Function.comp_def,neg_neg] using h
  have small : ∀ᶠ M : ℕ in atTop, (log (M:ℝ))^E<1/(64*(8*K)) :=
    van.eventually (gt_mem_nhds (show (0:ℝ)<1/(64*(8*K)) by positivity))
  filter_upwards [eventually_ge_atTop (512:ℕ),(tendsto_atTop.1 ltTop) 4,small] with M hm hl sm
  intro k hk A a₀ u v bounds split greedy i hi
  let L := log (M:ℝ)
  let R := ∑ j∈(compositeOccurrences A a₀ u v).filter
      (fun j=>1<(splitLabel u v i).gcd (splitLabel u v j)),
      ((splitLabel u v i).gcd (splitLabel u v j):ℝ)
  have Lp : 0<L := by dsimp [L]; linarith
  have weighted := growing_rank_weighted_row z zp zl M k hm hl A a₀ u v bounds split greedy i hi
  change R*z^k*L≤8*K*(M:ℝ)*L^z*(1+z)^k at weighted
  have powL : L^(z-1)*L=L^z := by
    rw [← Real.rpow_add_one Lp.ne']
    congr 1
    ring
  have powB : b^k*z^k=(1+z)^k := by rw [←mul_pow,bz]
  have eq : (8*K*(M:ℝ)*L^(z-1)*b^k)*z^k*L=
      8*K*(M:ℝ)*L^z*(1+z)^k := by
    calc
      _ = 8*K*(M:ℝ)*(L^(z-1)*L)*(b^k*z^k) := by ring
      _ = _ := by rw [powL,powB]
  have row : R≤8*K*(M:ℝ)*L^(z-1)*b^k := by
    by_contra! bad
    have h := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right bad (pow_pos zp k)) Lp
    rw [eq] at h
    exact (not_lt_of_ge weighted) h
  have powbound : b^k≤L^(c*log b) := by
    calc
      _ = exp (log b*(k:ℝ)) := by rw [← Real.rpow_natCast,Real.rpow_def_of_pos bp]
      _ ≤ exp (log L*(c*log b)) := by
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_left hk (Real.log_nonneg b1.le)
        change log b*(k:ℝ)≤log b*(c*log L) at h
        nlinarith only [h]
      _ = _ := (Real.rpow_def_of_pos Lp _).symm
  have coeff : 8*K*L^E≤1/64 := by
    have h := (lt_div_iff₀ (show 0<64*(8*K) by positivity)).mp sm
    change L^E*(64*(8*K))<1 at h
    have heq : L^E*(64*(8*K))=64*(8*K*L^E) := by ring
    rw [heq, mul_comm 64 (8*K*L^E)] at h
    exact ((lt_div_iff₀ (show (0:ℝ)<64 by norm_num)).mpr h).le
  change R≤(M:ℝ)/64
  calc
    R ≤ 8*K*(M:ℝ)*L^(z-1)*b^k := row
    _ ≤ 8*K*(M:ℝ)*L^(z-1)*L^(c*log b) :=
      mul_le_mul_of_nonneg_left powbound (by positivity)
    _ = 8*K*(M:ℝ)*L^E := by
      dsimp [E]
      rw [Real.rpow_add Lp]
      ring
    _ = (8*K*L^E)*(M:ℝ) := by ring
    _ ≤ (1/64)*(M:ℝ) := mul_le_mul_of_nonneg_right coeff (Nat.cast_nonneg M)
    _ = _ := by ring

/-- Main growing-rank theorem, for arbitrary integer intervals and
every parameter pair in the strict admissible range. -/
theorem signedTau_le_growing_prime_factors (z c : ℝ) (zp : 0<z) (zl : z<1)
    (crit : c*log (1+1/z)<1-z) :
    ∀ᶠ M : ℕ in atTop, ∀ (k : ℕ), (k:ℝ)≤c*log (log (M:ℝ)) →
      ∀ (A : Finset ℕ) (x : ℤ), A.Nonempty →
      (∀ a∈A,2≤a ∧ a≤M ∧ a.primeFactorsList.length≤k) →
      signedTau A (signedWindow x M)≤2*A.card-1 := by
  classical
  filter_upwards [eventually_ge_atTop (64:ℕ),growing_rank_gcd_row_budget z c zp zl crit] with M hm row
  intro k hk A x ne bounds
  obtain ⟨a₀,ha₀⟩ := ne
  have existsSplit (a : ℕ) :
      ∃ u v : ℕ, a∈A → a=u*v ∧
        ∀ h∈[u,v],∀ p,p.Prime→p∣h→h^2≤a*p := by
    by_cases ha : a∈A
    · obtain ⟨u,v,_,_,e,g⟩ := prime_factor_split a (bounds a ha).1
      exact ⟨u,v,fun _=>⟨e,g⟩⟩
    · exact ⟨1,1,fun h=>False.elim (ha h)⟩
  choose u v huv using existsSplit
  have split : ∀ a∈A,a=u a*v a := fun a ha=>(huv a ha).1
  have greedy : ∀ a∈A,∀ h∈[u a,v a],∀ p,p.Prime→p∣h→h^2≤a*p :=
    fun a ha=>(huv a ha).2
  have positive (s : ℕ) : tau A (window s M)≤2*A.card-1 :=
    tau_le_gcd_budget_split A s M a₀ u v ha₀ hm
      (fun a ha=>⟨(bounds a ha).1,(bounds a ha).2.1⟩) split greedy
      (row k hk A a₀ u v bounds split greedy)
  have n := card_pos.mpr (show A.Nonempty from ⟨a₀,ha₀⟩)
  exact signedTau_le_of_positive_windows A M
    (fun a ha=>⟨by have := (bounds a ha).1; omega,(bounds a ha).2.1⟩)
    (2*A.card-1) (by omega) positive x

/-- Exact rational certificate for the numerical parameter in §4.
The finite exponential series has excess 23/3645 over 34/9. -/
theorem growing_rank_constant_certificate :
    (12/25:ℝ)*log (1+1/(9/25:ℝ))<1-(9/25:ℝ) := by
  have series := Real.sum_le_exp_of_nonneg (show (0:ℝ)≤4/3 by norm_num) 6
  have rat : (34/9:ℝ)<∑ j∈range 6,(4/3:ℝ)^j/(j.factorial:ℝ) := by
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have expb := rat.trans_le series
  have logb : log (34/9:ℝ)<4/3 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr expb
  rw [show (1+1/(9/25:ℝ))=34/9 by norm_num]
  linarith only [logb]

/-- The explicit 0.48 log log M rank threshold of the report. -/
theorem signedTau_le_growing_prime_factors_048 :
    ∀ᶠ M : ℕ in atTop, ∀ (k : ℕ), (k:ℝ)≤(12/25:ℝ)*log (log (M:ℝ)) →
      ∀ (A : Finset ℕ) (x : ℤ), A.Nonempty →
      (∀ a∈A,2≤a ∧ a≤M ∧ a.primeFactorsList.length≤k) →
      signedTau A (signedWindow x M)≤2*A.card-1 :=
  signedTau_le_growing_prime_factors (9/25) (12/25) (by norm_num) (by norm_num)
    growing_rank_constant_certificate

end
end Erdos708
