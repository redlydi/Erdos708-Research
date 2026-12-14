import Erdos708.PrimePowerBand
import Erdos708.DenseFactorial
import Erdos708.AnchorPaymentCompletion

namespace Erdos708
open Finset Filter Real
open scoped Topology
noncomputable section

def exactPowerBand (a b : ℝ) (M : ℕ) :=
  primesTo ⌊exp (b*log (M:ℝ))⌋₊ \ primesTo ⌊exp (a*log (M:ℝ))⌋₊

private theorem band_prime (a b : ℝ) (M p : ℕ) (hp : p∈exactPowerBand a b M) :
    p.Prime := (mem_filter.mp (mem_sdiff.mp hp).1).2

private theorem band_lower (a b : ℝ) (M p : ℕ) (hp : p∈exactPowerBand a b M) :
    exp (a*log (M:ℝ))<(p:ℝ) := by
  have h : ⌊exp (a*log (M:ℝ))⌋₊<p := by
    by_contra! h
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le h),band_prime a b M p hp⟩)
  exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_of_lt h)

private theorem band_card (a b : ℝ) (M : ℕ) (bp : 0≤b) (mp : 1≤M) :
    ((exactPowerBand a b M).card:ℝ)≤2*exp (b*log (M:ℝ)) := by
  have sub : exactPowerBand a b M⊆range (⌊exp (b*log (M:ℝ))⌋₊+1) :=
    fun p hp=>(mem_filter.mp (mem_sdiff.mp hp).1).1
  have h : ((exactPowerBand a b M).card:ℝ)≤((range (⌊exp (b*log (M:ℝ))⌋₊+1)).card:ℝ) := by
    exact_mod_cast card_le_card sub
  rw [card_range,Nat.cast_add,Nat.cast_one] at h
  have fl := Nat.floor_le (exp_pos (b*log (M:ℝ))).le
  have ex : 1≤exp (b*log (M:ℝ)) := Real.one_le_exp_iff.mpr
    (mul_nonneg bp (log_nonneg (by exact_mod_cast mp)))
  linarith

private theorem band_mass_tendsto (a b : ℝ) (ap : 0<a) (ab : a≤b) :
    Tendsto (fun M : ℕ=>reciprocalMass (exactPowerBand a b M)) atTop (𝓝 (log (b/a))) := by
  have tl : Tendsto (fun M : ℕ=>log (M:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨T,hT⟩ := prime_power_band_mass_limit a b ap ab ε ep
  filter_upwards [tl.eventually_ge_atTop T] with M hM
  simpa [Real.dist_eq,reciprocalMass,exactPowerBand] using hT (log (M:ℝ)) hM

/-- All fixed canonical factorial moments strictly below the product
boundary converge to the corresponding powers of Mertens mass.
The floor and repeated-label errors are both controlled explicitly. -/
theorem canonical_power_band_factorial_limit (a b : ℝ) (k : ℕ)
    (ap : 0<a) (ab : a≤b) (bk : b*k<1) :
    Tendsto (fun M : ℕ=>factorialAverage M 1 (exactPowerBand a b M) k)
      atTop (𝓝 ((log (b/a))^k)) := by
  let P := fun M=>exactPowerBand a b M
  let S := fun M=>reciprocalMass (P M)
  let δ := fun M : ℕ=>exp ((-a)*log (M:ℝ))
  let r := fun M=>max (S M-k*δ M) 0
  let err := fun M : ℕ=>(2:ℝ)^k*exp ((b*k-1)*log (M:ℝ))
  let ell := log (b/a)
  have ln : 0≤ell := log_nonneg ((le_div_iff₀ ap).mpr (by simpa using ab))
  have logt : Tendsto (fun M : ℕ=>log (M:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have st : Tendsto S atTop (𝓝 ell) := band_mass_tendsto a b ap ab
  have dt : Tendsto δ atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (by linarith : -a<0)).mpr logt)
  have et : Tendsto err atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (by linarith : b*(k:ℝ)-1<0)).mpr logt)
    simpa [err] using h.const_mul ((2:ℝ)^k)
  have rt : Tendsto r atTop (𝓝 ell) := by
    have h := (st.sub (dt.const_mul (k:ℝ))).max (tendsto_const_nhds (x:=0))
    simpa only [r,mul_zero,sub_zero,max_eq_left ln] using h
  have loT : Tendsto (fun M=>r M^k-err M) atTop (𝓝 (ell^k)) := by
    simpa using (rt.pow k).sub et
  have hiT : Tendsto (fun M=>S M^k) atTop (𝓝 (ell^k)) := st.pow k
  have both : ∀ᶠ M : ℕ in atTop,
      r M^k-err M≤factorialAverage M 1 (P M) k ∧
      factorialAverage M 1 (P M) k≤S M^k := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with M hm
    have mp : 0<M := by omega
    have mr : (0:ℝ)<M := by exact_mod_cast mp
    have pprime (p : ℕ) (hp : p∈P M) : p.Prime := band_prime a b M p hp
    have atom (p : ℕ) (hp : p∈P M) : (1:ℝ)/p≤δ M := by
      have le := one_div_le_one_div_of_le (exp_pos _) (band_lower a b M p hp).le
      simpa [δ,Real.exp_neg,neg_mul,one_div] using le
    have room : r M=0 ∨ r M+k*δ M≤S M := by
      by_cases h : S M-k*δ M≤0
      · exact Or.inl (max_eq_right h)
      · right
        dsimp [r]
        rw [max_eq_left (le_of_not_ge h)]
        ring_nf
        exact le_rfl
    have h := factorial_average_bounds M 1 (P M) k mp one_pos
      (fun p hp=>(pprime p hp).pos)
      (fun p hp q hq ne=>(Nat.coprime_primes (pprime p hp) (pprime q hq)).mpr ne)
      (fun p _=>Nat.coprime_one_left p) (r M) (δ M) (le_max_right _ _)
      (exp_pos _).le atom room
    have ce : ((P M).card:ℝ)^k/M≤err M := by
      have card := band_card a b M (ap.le.trans ab) hm
      refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) card _) mr.le).trans_eq ?_
      dsimp [err]
      calc
        _ = (2:ℝ)^k*(exp (b*log (M:ℝ)))^k / exp (log (M:ℝ)) := by rw [mul_pow,exp_log mr]
        _ = _ := by
          rw [mul_div_assoc,← Real.exp_nat_mul,← Real.exp_sub]
          congr 2 <;> ring
    constructor
    · have e := h.1
      simp only [Nat.cast_one,div_one] at e
      linarith only [e,ce]
    · simpa only [Nat.cast_one,div_one] using h.2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' loT hiT
    (both.mono fun _ h=>h.1) (both.mono fun _ h=>h.2)

/-- Strict lower power-band endpoint forces the canonical rank bound,
without any assumption of independence. -/
theorem canonical_power_band_rank (a b : ℝ) (M n j : ℕ)
    (mp : 1<M) (np : 0<n) (nm : n≤M) (jp : 0<j)
    (cost : 1≤a*j) :
    ((exactPowerBand a b M).filter (·∣n)).card<j := by
  classical
  let Q := (exactPowerBand a b M).filter (·∣n)
  by_contra! h
  change j≤Q.card at h
  have qn : Q.Nonempty := card_pos.mp (lt_of_lt_of_le jp h)
  let p := Q.min' qn
  have hp : p∈Q := min'_mem _ _
  have pp : p.Prime := band_prime a b M p (mem_filter.mp hp).1
  have lo : p^Q.card≤Q.prod id := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _=>Nat.zero_le _) (fun q hq=>min'_le _ _ hq)
  have dv : Q.prod id∣n := prod_primes_dvd n (s:=Q)
    (fun q hq=>(Nat.prime_iff.mp (band_prime a b M q (mem_filter.mp hq).1))) (fun q hq=>(mem_filter.mp hq).2)
  have le := (pow_le_pow_right₀ pp.pos h).trans (lo.trans ((Nat.le_of_dvd np dv).trans nm))
  have leR : (p:ℝ)^j≤M := by exact_mod_cast le
  have hlog : 0<log (M:ℝ) := log_pos (by exact_mod_cast mp)
  have e := pow_lt_pow_left₀ (band_lower a b M p (mem_filter.mp hp).1) (exp_pos _).le jp.ne'
  have e' : exp ((a*(j:ℝ))*log (M:ℝ))<(p:ℝ)^j := by
    rw [show a*(j:ℝ)*log (M:ℝ)=(j:ℝ)*(a*log (M:ℝ)) by ring,Real.exp_nat_mul]
    exact e
  have l : (M:ℝ)≤exp ((a*(j:ℝ))*log (M:ℝ)) := by
    calc
      (M:ℝ)=exp (log (M:ℝ)) := (exp_log (by positivity)).symm
      _≤_ := exp_le_exp.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr cost) hlog.le])
  exact (not_lt_of_ge leR) (l.trans_lt e')

/-- The exact signed fourth-order canonical hinge and its source
excess frequency in §4.1, for the original .26--.27 prime band. -/
theorem joint_canonical_fourth_order_limit :
    let P := fun M=>exactPowerBand (26/100) (27/100) M
    let ell := log (27/26)
    Tendsto (fun M : ℕ=>(∑ n∈window 0 M,
      max ((4:ℝ)/5*saturationLoad (P M) n-1) 0)/(M:ℝ))
      atTop (𝓝 (3*ell^2/10-ell^3/15)) ∧
    Tendsto (fun M : ℕ=>(∑ n∈window 0 M,
      max ((4:ℝ)/5*saturationLoad (P M) n-2) 0)/(M:ℝ))
      atTop (𝓝 (ell^3/15)) := by
  intro P ell
  have h2 := canonical_power_band_factorial_limit (26/100) (27/100) 2 (by norm_num) (by norm_num) (by norm_num)
  have h3 := canonical_power_band_factorial_limit (26/100) (27/100) 3 (by norm_num) (by norm_num) (by norm_num)
  have t2 : Tendsto (fun M=>factorialAverage M 1 (P M) 2) atTop (𝓝 (ell^2)) := by
    convert h2 using 2 <;> norm_num [P,ell]
  have t3 : Tendsto (fun M=>factorialAverage M 1 (P M) 3) atTop (𝓝 (ell^3)) := by
    convert h3 using 2 <;> norm_num [P,ell]
  have point (M n : ℕ) (hm : 1<M) (hn : n∈window 0 M) :
      max ((4:ℝ)/5*saturationLoad (P M) n-1) 0 =
        3/10*falling 2 (saturationLoad (P M) n)-1/15*falling 3 (saturationLoad (P M) n) ∧
      max ((4:ℝ)/5*saturationLoad (P M) n-2) 0 =
        1/15*falling 3 (saturationLoad (P M) n) := by
    have hh : 0<n ∧ n≤M := by simpa [window] using hn
    have rank := canonical_power_band_rank (26/100) (27/100) M n 4 hm hh.1 hh.2 (by norm_num) (by norm_num)
    let r := ((P M).filter (·∣n)).card
    have le : r≤3 := by change r<4 at rank; omega
    have eq : saturationLoad (P M) n=(r:ℝ) := by simp [r,saturationLoad,sum_boole]
    rw [eq]
    have cases : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
    rcases cases with h|h|h|h <;> rw [h] <;> norm_num [falling]
  have e₁ : ∀ᶠ M : ℕ in atTop,
      (∑ n∈window 0 M,max ((4:ℝ)/5*saturationLoad (P M) n-1) 0)/(M:ℝ)=
        3/10*factorialAverage M 1 (P M) 2-1/15*factorialAverage M 1 (P M) 3 := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with M hm
    rw [sum_congr rfl (fun n hn=>(point M n (by omega) hn).1)]
    simp only [sum_sub_distrib,← mul_sum,sub_div,mul_div_assoc,factorialAverage,one_dvd,if_true]
  have e₂ : ∀ᶠ M : ℕ in atTop,
      (∑ n∈window 0 M,max ((4:ℝ)/5*saturationLoad (P M) n-2) 0)/(M:ℝ)=
        1/15*factorialAverage M 1 (P M) 3 := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with M hm
    rw [sum_congr rfl (fun n hn=>(point M n (by omega) hn).2)]
    simp only [← mul_sum,mul_div_assoc,factorialAverage,one_dvd,if_true]
  constructor
  · have h := ((t2.const_mul (3/10:ℝ)).sub (t3.const_mul (1/15:ℝ))).congr' (e₁.mono fun _ h=>h.symm)
    convert h using 1 <;> ring
  · have h := (t3.const_mul (1/15:ℝ)).congr' (e₂.mono fun _ h=>h.symm)
    convert h using 1 <;> ring

end
end Erdos708
