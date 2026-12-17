import Erdos708.PrimeLog

namespace Erdos708
open Finset Real
noncomputable section

private theorem log_floor_exp_bounds (x : ℝ) (hx : 2 ≤ x) :
    2 ≤ ⌊exp x⌋₊ ∧ x-1 ≤ log (⌊exp x⌋₊:ℕ) ∧ log (⌊exp x⌋₊:ℕ) ≤ x := by
  have ex := exp_pos x
  have elo := add_one_le_exp x
  have n2 : 2 ≤ ⌊exp x⌋₊ := (Nat.le_floor_iff' (by decide : (2:ℕ) ≠ 0)).mpr
    (by norm_num; linarith)
  have npos : (0:ℝ)<(⌊exp x⌋₊:ℕ) := by
    exact_mod_cast (show 0<⌊exp x⌋₊ by omega)
  have fl := Nat.floor_le ex.le
  have fu := Nat.lt_floor_add_one (exp x)
  have half : exp x/2 ≤ (⌊exp x⌋₊:ℕ) := by linarith
  have low := log_le_log (by positivity : 0<exp x/2) half
  rw [log_div ex.ne' (by norm_num),log_exp] at low
  have l2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have up := log_le_log npos fl
  rw [log_exp] at up
  exact ⟨n2,by linarith only [low,l2],up⟩

private theorem loglog_floor_exp_error (x : ℝ) (hx : 2 ≤ x) :
    |log (log (⌊exp x⌋₊:ℕ))-log x| ≤ 1/(x-1) := by
  obtain ⟨_,lo,hi⟩ := log_floor_exp_bounds x hx
  let y := log (⌊exp x⌋₊:ℕ)
  change x-1≤y at lo
  change y≤x at hi
  have yp : 0<y := by linarith
  have xp : 0<x := by linarith
  have ml := log_le_log yp hi
  have q := log_le_sub_one_of_pos (div_pos xp yp)
  rw [log_div xp.ne' yp.ne'] at q
  have eq : x/y-1=(x-y)/y := by rw [sub_div,div_self yp.ne']
  rw [eq] at q
  have e : (x-y)/y≤1/y := div_le_div_of_nonneg_right (by linarith) yp.le
  have inv : 1/y≤1/(x-1) := div_le_div_of_nonneg_left (by norm_num) (by linarith) lo
  change |log y-log x|≤1/(x-1)
  rw [abs_of_nonpos (sub_nonpos.mpr ml)]
  linarith only [q,e,inv]

/-- Quantitative Mertens mass of a genuine power band, including the
rounding of both real endpoints. Writing t=log M gives precisely the
prime bands used in the joint-threshold arithmetic examples. -/
theorem prime_power_band_mass_error (a b t : ℝ) (ap : 0<a) (ab : a≤b)
    (atwo : 2≤a*t) :
    |(∑ p ∈ primesTo ⌊exp (b*t)⌋₊ \ primesTo ⌊exp (a*t)⌋₊, 1/(p:ℝ)) -
      log (b/a)| ≤ 12/(a*t-1) := by
  classical
  let L := ⌊exp (a*t)⌋₊
  let U := ⌊exp (b*t)⌋₊
  have tp : 0<t := by
    by_contra! h
    have z := mul_nonpos_of_nonneg_of_nonpos ap.le h
    linarith
  have bp : 0<b := ap.trans_le ab
  have eab : a*t≤b*t := mul_le_mul_of_nonneg_right ab tp.le
  have btwo := atwo.trans eab
  obtain ⟨l2,ll,lu⟩ := log_floor_exp_bounds (a*t) atwo
  obtain ⟨u2,ul,uu⟩ := log_floor_exp_bounds (b*t) btwo
  have le : L≤U := Nat.floor_mono (exp_le_exp.mpr eab)
  have sub : primesTo L⊆primesTo U := by
    intro p hp
    obtain ⟨pr,pp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp pr).trans_le (Nat.succ_le_succ le)),pp⟩
  have sd : (∑ p ∈ primesTo U \ primesTo L, 1/(p:ℝ)) =
      (∑ p ∈ primesTo U, 1/(p:ℝ))-(∑ p ∈ primesTo L, 1/(p:ℝ)) := by
    have h := sum_sdiff (f := fun p : ℕ=>1/(p:ℝ)) sub
    linarith only [h]
  have mert := prime_reciprocal_band_estimate L U l2 le
  rw [← sd] at mert
  have lerr := loglog_floor_exp_error (a*t) atwo
  have uerr := loglog_floor_exp_error (b*t) btwo
  change |log (log (L:ℝ))-log (a*t)|≤1/(a*t-1) at lerr
  change |log (log (U:ℝ))-log (b*t)|≤1/(b*t-1) at uerr
  have eq : log (b*t)-log (a*t)=log (b/a) := by
    rw [log_mul bp.ne' tp.ne',log_mul ap.ne' tp.ne',log_div bp.ne' ap.ne']
    ring
  have lp : 0<a*t-1 := by linarith
  have inv : 10/log (L:ℝ)≤10/(a*t-1) :=
    div_le_div_of_nonneg_left (by norm_num) lp ll
  have inv' : 1/(b*t-1)≤1/(a*t-1) :=
    div_le_div_of_nonneg_left (by norm_num) lp (by linarith only [eab])
  change |(∑ p ∈ primesTo U \ primesTo L, 1/(p:ℝ))-log (b/a)|≤_
  rw [← eq]
  obtain ⟨mlo,mhi⟩ := abs_le.mp mert
  obtain ⟨llo,lhi⟩ := abs_le.mp lerr
  obtain ⟨ulo,uhi⟩ := abs_le.mp uerr
  apply abs_le.mpr
  constructor <;>
    simp only [div_eq_mul_inv] at * <;>
    linarith only [mlo,mhi,llo,lhi,ulo,uhi,inv,inv']

/-- Uniform epsilon version of the power-band mass limit. -/
theorem prime_power_band_mass_limit (a b : ℝ) (ap : 0<a) (ab : a≤b) (ε : ℝ) (ep : 0<ε) :
    ∃ T : ℝ, ∀ t≥T,
      |(∑ p ∈ primesTo ⌊exp (b*t)⌋₊ \ primesTo ⌊exp (a*t)⌋₊, 1/(p:ℝ)) -
        log (b/a)| < ε := by
  refine ⟨(2+12/ε)/a,?_⟩
  intro t ht
  have h := (div_le_iff₀ ap).mp ht
  have h0 : 0≤12/ε := by positivity
  have atwo : 2≤a*t := by linarith only [h,h0]
  have lp : 0<a*t-1 := by linarith
  refine (prime_power_band_mass_error a b t ap ab atwo).trans_lt ?_
  apply (div_lt_iff₀ lp).mpr
  have e := mul_le_mul_of_nonneg_left h ep.le
  have eq : ε*(2+12/ε)=2*ε+12 := by field_simp [ep.ne'] <;> ring
  rw [eq] at e
  nlinarith only [e,ep]

end
end Erdos708
