import Erdos708.CappedActualPredecessor
import Erdos708.CappedAdaptiveExternalExpense
namespace Erdos708
open Finset Filter Real
noncomputable section

/-- §5 (9), the single external prime exclusion has no rank/logarithmic
factor. The same estimate includes the h-only bank. -/
theorem capped_one_external_base_expense (k U : ℕ) (H : ℝ)
    (up : 0<U) (h1 : 1≤H) (one : (k.primeFactors \ primesTo U).card ≤ 1) :
    let Q := k.primeFactors \ primesTo U
    (H+1)*(∑ p ∈ Q, 1/(p:ℝ))+(Q.card:ℝ) ≤
      2*(1/(U:ℝ)+1/H)*H := by
  intro Q
  have Hp : 0<H := zero_lt_one.trans_le h1
  have Up : (0:ℝ)<U := Nat.cast_pos.mpr up
  have q1 : (Q.card:ℝ) ≤ 1 := by exact_mod_cast one
  have pay : (∑ p ∈ Q, 1/(p:ℝ)) ≤ 1/(U:ℝ) := calc
    _ ≤ ∑ _p ∈ Q, 1/(U:ℝ) := sum_le_sum (fun p hp => by
      have pp : p.Prime := Nat.prime_of_mem_primeFactors ((mem_sdiff.mp hp).1)
      have gt : U<p := by
        by_contra! h
        exact (mem_sdiff.mp hp).2 (by simp [primesTo, pp, Nat.lt_succ_of_le h])
      exact one_div_le_one_div_of_le Up (by exact_mod_cast gt.le))
    _ = (Q.card:ℝ)*(1/(U:ℝ)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right q1 (by positivity : 0≤1/(U:ℝ))
  have p := mul_le_mul_of_nonneg_left pay (show 0≤H+1 by positivity)
  have left := mul_le_mul_of_nonneg_right (show H+1≤2*H by linarith only [h1])
    (show 0≤1/(U:ℝ) by positivity)
  have eq : 2*(1/(U:ℝ)+1/H)*H=2*H*(1/(U:ℝ))+2 := by
    field_simp [Hp.ne',Up.ne'] <;> ring
  rw [eq]
  linarith only [p,left,q1]

/-- §5 (9), the single omitted external base expense, even after
multiplication by B, is uniformly small relative to reference mass. -/
theorem capped_one_external_base_expense_uniform (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      ∀ (k : ℕ) (H : ℝ), cappedAdaptivePZero M A ≤ H →
      let U := cappedAdaptiveU M A
      let Pu := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
      let Q := k.primeFactors \ primesTo U
      Q.card ≤ 1 →
      cappedAdaptiveB M A*((H+1)*(∑ p ∈ Q, 1/(p:ℝ))+(Q.card:ℝ)) ≤ ε*(H*Pu) := by
  let C := exp (1+log 4/log 2-log (log 2)+2/log 2)
  have cp : 0<C := exp_pos _
  have lt : Tendsto (fun M : ℕ => log (M:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [lt.eventually_ge_atTop (2:ℝ),capped_actual_adaptive_scales,
    capped_actual_adaptive_bank_geometry,
    capped_actual_adaptive_V_budget (ε/(8*C)) (by positivity)]
    with M lpow scales geom small
  intro A range lower k H HH U Pu Q one
  let L := log (M:ℝ)
  let V := cappedAdaptiveV M A
  let B := cappedAdaptiveB M A
  obtain ⟨hu,_,_,h16,_,same,hs⟩ := geom A range lower H HH
  have H1 : 1≤H := by linarith only [h16]
  have Hp : 0<H := zero_lt_one.trans_le H1
  have Hu : (U:ℝ)≤H := same.trans (hs.trans (by
    apply sqrt_le_iff.mpr
    exact ⟨by linarith only [h16], by nlinarith only [h16]⟩))
  have lp : 0<L := (by norm_num : (0:ℝ)<2).trans_le lpow
  have up : 0<U := by omega
  have Ur : (0:ℝ)<U := Nat.cast_pos.mpr up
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
  have b0 : 0≤B := (log_nonneg (show 1≤L by linarith only [lpow])).trans (le_max_right _ _)
  have bl : B≤L := max_le (by linarith only [range,lp]) (log_le_self lp.le)
  have finite := capped_one_external_base_expense k U H up H1 one
  change B*((H+1)*(∑ p ∈ Q, 1/(p:ℝ))+(Q.card:ℝ)) ≤ ε*(H*Pu)
  calc
    _ ≤ B*(2*(1/(U:ℝ)+1/H)*H) := mul_le_mul_of_nonneg_left finite b0
    _ ≤ L*(2*(2/L^2+2/L^2)*H) :=
      mul_le_mul bl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add invU invH) (by norm_num)) Hp.le)
        (by positivity) lp.le
    _ = 8*(H/L) := by field_simp [lp.ne']; ring
    _ ≤ 8*((H/L)*((C*Pu)*V)) := by
      have h := mul_le_mul_of_nonneg_left prod (show 0≤H/L by positivity)
      rw [mul_one] at h
      exact mul_le_mul_of_nonneg_left h (by norm_num)
    _ = ((8*C)*(V/L))*(H*Pu) := by ring
    _ ≤ _ := by
      have h := (le_div_iff₀ (show 0<8*C by positivity)).mp (small A range)
      exact mul_le_mul_of_nonneg_right (by simpa only [mul_comm] using h) mass0

/-- §5 (9), the explicit sieve relative error multiplied by B tends
uniformly to zero throughout the adaptive range. -/
theorem capped_saturated_sieve_error_uniform (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveB M A *
        (2*(5*exp (9/10)*exp (-90*cappedAdaptiveEll M A))) ≤ ε := by
  let C := 10*exp (9/10)
  have cp : 0<C := by dsimp [C]; positivity
  have lt : Tendsto (fun M : ℕ => log (M:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have dt := tendsto_log_atTop.comp lt
  have et := tendsto_log_atTop.comp dt
  filter_upwards [dt.eventually_ge_atTop (1:ℝ),
    et.eventually_ge_atTop (-(log (ε/C))/89)]
    with M hd he
  intro A
  let B := cappedAdaptiveB M A
  let ell := cappedAdaptiveEll M A
  let D := log (log (M:ℝ))
  have db : D ≤ B := le_max_right _ _
  have dp : 0<D := zero_lt_one.trans_le hd
  have bp : 0<B := dp.trans_le db
  have ellB : exp ell = B := exp_log bp
  have hh : -(log (ε/C))/89 ≤ ell := he.trans (log_le_log dp db)
  have hh' : -89*ell ≤ log (ε/C) := by linarith only [hh]
  have small : exp (-89*ell) ≤ ε/C := (exp_le_exp.mpr hh').trans_eq (exp_log (div_pos ep cp))
  change B*(2*(5*exp (9/10)*exp (-90*ell))) ≤ ε
  calc
    _ = C*(exp ell*exp (-90*ell)) := by rw [ellB]; dsimp [C]; ring
    _ = C*exp (-89*ell) := by rw [← exp_add]; congr 2; ring
    _ ≤ C*(ε/C) := mul_le_mul_of_nonneg_left small cp.le
    _ = _ := by field_simp [cp.ne']

/-- Turn the two actual-bank sieve estimates into a relative count
comparison, without any lower bound on the selected source cardinal. -/
theorem capped_saturated_relative_count
    (B ε alpha rho source target cost : ℝ)
    (ep : 0 ≤ ε) (ap : 0 ≤ alpha) (rp : 0 ≤ rho) (be : ε ≤ B)
    (src : source ≤ (1+alpha)*rho)
    (tgt : (1-alpha)*rho - cost ≤ target)
    (error : B*(2*alpha*rho+cost) ≤ ε*rho) :
    (B-ε)*source ≤ B*target := by
  have bn : 0 ≤ B := ep.trans be
  have h₁ := mul_le_mul_of_nonneg_left src (sub_nonneg.mpr be)
  have h₂ := mul_le_mul_of_nonneg_left tgt bn
  nlinarith only [h₁,h₂,error,mul_nonneg (mul_nonneg ep ap) rp]
/-- §5 (9), uniform relative comparison with explicit capped adaptive
parameters and a zero- or one-external-base actual exact bank. -/
theorem capped_saturated_actual_relative_bank (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      ∀ (s k : ℕ), 0<k →
      cappedAdaptivePZero M A ≤ (M:ℝ)/k →
      let U := cappedAdaptiveU M A
      let Q := k.primeFactors \ primesTo U
      Q.card ≤ 1 →
      ∀ S : Finset ℕ, S ⊆ cappedActualExactBank 0 M k U →
      (cappedAdaptiveB M A-ε)*(S.card:ℝ) ≤
        cappedAdaptiveB M A*((cappedActualExactBank s M k U).card:ℝ) := by
  have ep2 : 0<ε/2 := by positivity
  have lt : Tendsto (fun M : ℕ => log (M:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have dt := tendsto_log_atTop.comp lt
  filter_upwards [capped_actual_adaptive_bank_geometry,
    capped_one_external_base_expense_uniform (ε/2) ep2,
    capped_saturated_sieve_error_uniform (ε/2) ep2, dt.eventually_ge_atTop ε]
    with M geom expense sieve hd
  intro A range lower s k kp HH U Q one S sub
  let B := cappedAdaptiveB M A
  let ell := cappedAdaptiveEll M A
  let H := (M:ℝ)/k
  let V := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
  let alpha := 5*exp (9/10)*exp (-90*ell)
  let cost := (H+1)*(∑ p ∈ Q, 1/(p:ℝ))+(Q.card:ℝ)
  obtain ⟨hu,vl,el,h16,len,_,_⟩ := geom A range lower H HH
  have src := capped_actual_exact_bank_bounds 0 M k U ell kp hu vl el len
  have tgt := capped_actual_exact_bank_bounds s M k U ell kp hu vl el len
  have src' : (S.card:ℝ) ≤ (1+alpha)*(H*V) :=
    (Nat.cast_le.mpr (card_le_card sub)).trans src.2
  have tgt' : (1-alpha)*(H*V)-cost ≤ ((cappedActualExactBank s M k U).card:ℝ) := tgt.1
  have be : ε ≤ B := hd.trans (le_max_right _ _)
  have ap : 0 ≤ alpha := by dsimp [alpha]; positivity
  have rp : 0 ≤ H*V := mul_nonneg (by linarith only [h16]) (prod_nonneg (fun p hp => by
    have pp : p.Prime := (mem_filter.mp hp).2
    have p1 : (1:ℝ)≤p := by exact_mod_cast pp.one_lt.le
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr p1)))
  have hx : B*cost ≤ (ε/2)*(H*V) := expense A range lower k H HH one
  have hy : B*(2*alpha) ≤ ε/2 := sieve A
  have hy' := mul_le_mul_of_nonneg_right hy rp
  apply capped_saturated_relative_count B ε alpha (H*V) _ _ cost ep.le ap rp be src' tgt'
  rw [mul_add, ← mul_assoc B]
  exact (add_le_add hy' hx).trans_eq (by ring)

end
end Erdos708
