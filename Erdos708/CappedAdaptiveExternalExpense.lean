import Erdos708.CappedAdaptiveBankGeometry
import Erdos708.CappedAdaptiveShort

namespace Erdos708
open Finset Filter Real
noncomputable section

/-- §4 (7): the omitted bases in an exact-valuation bank have total
expense at most twice their count times the two reciprocal scales. -/
theorem capped_external_base_expense (M k U : ℕ) (H : ℝ)
    (kp : 0<k) (km : k≤M) (up : 0<U) (h1 : 1≤H) :
    let R := k.primeFactors\primesTo U
    (H+1)*(∑ p ∈ R, 1/(p:ℝ))+(R.card:ℝ) ≤
      (2/log (2:ℝ))*(log (M:ℝ))*(1/(U:ℝ)+1/H)*H := by
  intro R
  have Hp : 0<H := zero_lt_one.trans_le h1
  have Up : (0:ℝ)<U := Nat.cast_pos.mpr up
  have sb : R⊆k.primeFactors := sdiff_subset
  have pp (p : ℕ) (hp : p∈R) : p.Prime := Nat.prime_of_mem_primeFactors (sb hp)
  have pay : (∑ p ∈ R, 1/(p:ℝ)) ≤ (R.card:ℝ)/U := calc
    _ ≤ ∑ _p ∈ R, 1/(U:ℝ) := sum_le_sum (fun p hp => by
      have gt : U<p := by
        by_contra! h
        exact (mem_sdiff.mp hp).2 (by simp [primesTo, pp p hp, Nat.lt_succ_of_le h])
      exact one_div_le_one_div_of_le Up (by exact_mod_cast gt.le))
    _ = _ := by simp [div_eq_mul_inv]
  have pwr : 2^R.card ≤ k := calc
    2^R.card = ∏ _p ∈ R, (2:ℕ) := by simp
    _ ≤ ∏ p ∈ R, p := prod_le_prod' (fun p hp => (pp p hp).two_le)
    _ ≤ ∏ p ∈ k.primeFactors, p :=
      prod_le_prod_of_subset_of_one_le' sb (fun p hp _ =>
        (Nat.prime_of_mem_primeFactors hp).pos)
    _ ≤ k := Nat.le_of_dvd kp (Nat.prod_primeFactors_dvd k)
  have logs := log_le_log (by positivity : 0<(2:ℝ)^R.card)
    (by exact_mod_cast pwr.trans km : (2:ℝ)^R.card≤(M:ℝ))
  rw [log_pow] at logs
  have card : (R.card:ℝ) ≤ log (M:ℝ)/log 2 :=
    (le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr logs
  have pay1 := add_le_add_right (mul_le_mul_of_nonneg_left pay
    (show 0≤H+1 by linarith only [h1])) (R.card:ℝ)
  have pay2 : (H+1)*((R.card:ℝ)/U)+(R.card:ℝ) ≤
      (2*(R.card:ℝ))*(1/(U:ℝ)+1/H)*H := by
    have r0 : 0≤(R.card:ℝ)/U := by positivity
    have left := mul_le_mul_of_nonneg_right (show H+1≤2*H by linarith only [h1]) r0
    have eq : (2*(R.card:ℝ))*(1/(U:ℝ)+1/H)*H=2*H*((R.card:ℝ)/U)+2*R.card := by
      field_simp [Hp.ne',Up.ne']; ring
    rw [eq]
    linarith only [left, Nat.cast_nonneg (α:=ℝ) R.card]
  apply pay1.trans (pay2.trans ?_)
  have : 2*(R.card:ℝ)≤(2/log (2:ℝ))*(log (M:ℝ)) := by
    calc
      _ ≤ 2*(log (M:ℝ)/log 2) := mul_le_mul_of_nonneg_left card (by norm_num)
      _ = _ := by ring
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right this (by positivity)) Hp.le

/-- The extra roughness exclusions of the divided divisor cost
uniformly little relative to the reference bank mass. -/
theorem capped_actual_adaptive_external_base_expense_at_cutoff (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      ∀ (k : ℕ), 0<k → k≤M →
      let H := (M:ℝ)/k
      let U := cappedAdaptiveU M A
      2≤U → (U:ℝ)≤H →
      let Pu := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
      let R := k.primeFactors\primesTo U
      (H+1)*(∑ p ∈ R, 1/(p:ℝ))+(R.card:ℝ) ≤ ε*(H*Pu) := by
  let C := exp (1+log 4/log 2-log (log 2)+2/log 2)
  let K := (8/log 2)*C
  have l2 : 0<log (2:ℝ) := log_pos (by norm_num)
  have kp0 : 0<K := by dsimp [K,C]; positivity
  have lt : Tendsto (fun M : ℕ => log (M:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [lt.eventually_ge_atTop (2:ℝ),capped_actual_adaptive_scales,
    capped_actual_adaptive_V_budget (ε/K) (div_pos ep kp0)]
    with M lpow scales small
  intro A range lower k kp km H U hu Hu Pu R
  let L := log (M:ℝ)
  let V := cappedAdaptiveV M A
  have lp : 0<L := (by norm_num : (0:ℝ)<2).trans_le lpow
  have up : 0<U := by omega
  have Ur : (0:ℝ)<U := Nat.cast_pos.mpr up
  have H1 : 1≤H := (show (1:ℝ)≤(U:ℝ) by exact_mod_cast (show 1≤U by omega)).trans Hu
  have Hp : 0<H := zero_lt_one.trans_le H1
  have lU : 0<log (U:ℝ) := log_pos (by exact_mod_cast (show 1<U by omega))
  have f : L^2≤exp V := (scales A range).1
  have f2 : L^2/2 ≤ (U:ℝ) := by
    have low : L^2/2+1 ≤ exp V := (show L^2/2+1≤L^2 by nlinarith only [lpow]).trans f
    exact (le_sub_iff_add_le.mpr low).trans (sub_le_iff_le_add.mpr (Nat.lt_floor_add_one (exp V)).le)
  have Vup : log (U:ℝ)≤V := by
    simpa only [log_exp] using log_le_log Ur (Nat.floor_le (exp_pos V).le)
  have prod : 1 ≤ (C*Pu)*V := by
    have mertens := prime_mertens_product_lower U hu
    change 1/log (U:ℝ) ≤ C*Pu at mertens
    have low := (div_le_iff₀ lU).mp mertens
    have nn := (show 0≤1/log (U:ℝ) by positivity).trans mertens
    exact low.trans (mul_le_mul_of_nonneg_left Vup nn)
  have mass0 : 0≤H*Pu := mul_nonneg Hp.le (prod_nonneg (fun p hp => by
    have pp : p.Prime := (mem_filter.mp hp).2
    have p1 : (1:ℝ)≤p := by exact_mod_cast pp.one_lt.le
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr p1)))
  have invU : 1/(U:ℝ)≤2/L^2 := by
    convert one_div_le_one_div_of_le (show 0<L^2/2 by positivity) f2 using 1
    ring
  have invH : 1/H≤2/L^2 := (one_div_le_one_div_of_le Ur Hu).trans invU
  have finite := capped_external_base_expense M k U H kp km up H1
  change (H+1)*(∑ p ∈ R,1/(p:ℝ))+(R.card:ℝ) ≤ (2/log (2:ℝ))*L*(1/(U:ℝ)+1/H)*H at finite
  calc
    _ ≤ (2/log (2:ℝ))*L*(1/(U:ℝ)+1/H)*H := finite
    _ ≤ (2/log (2:ℝ))*L*(2/L^2+2/L^2)*H :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add invU invH) (by positivity)) Hp.le
    _ = (8/log (2:ℝ))*(H/L) := by field_simp [lp.ne',l2.ne']; ring
    _ ≤ (8/log (2:ℝ))*((H/L)*((C*Pu)*V)) := by
      have h := mul_le_mul_of_nonneg_left prod (show 0≤H/L by positivity)
      rw [mul_one] at h
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = (K*(V/L))*(H*Pu) := by dsimp [K]; ring
    _ ≤ ε*(H*Pu) := by
      have h := (le_div_iff₀ kp0).mp (small A range)
      exact mul_le_mul_of_nonneg_right (by simpa only [mul_comm] using h) mass0


/-- The extra roughness exclusions are small in particular on all
banks in the relative marker regime. -/
theorem capped_actual_adaptive_external_base_expense (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      ∀ (k : ℕ), 0<k → k≤M →
      let H := (M:ℝ)/k
      let U := cappedAdaptiveU M A
      H ≥ cappedAdaptivePZero M A →
      let Pu := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
      let R := k.primeFactors\primesTo U
      (H+1)*(∑ p ∈ R, 1/(p:ℝ))+(R.card:ℝ) ≤ ε*(H*Pu) := by
  filter_upwards [capped_actual_adaptive_external_base_expense_at_cutoff ε ep,
    capped_actual_adaptive_bank_geometry] with M expn geom
  intro A range lower k kp km H U HH Pu R
  obtain ⟨hu,_,_,h16,_,same,hs⟩ := geom A range lower H HH
  have Hu : (U:ℝ)≤H := same.trans (hs.trans (by
    apply sqrt_le_iff.mpr
    exact ⟨by linarith only [h16], by nlinarith only [h16]⟩))
  exact expn A range lower k kp km hu Hu

end
end Erdos708
