import Erdos708.CappedAdaptiveRegularGap
import Erdos708.CappedAdaptivePoolPrefixes
import Erdos708.CappedActualRegularSecond

namespace Erdos708
open Finset Filter Real
noncomputable section

/-- Predecessor (12), using actual adaptive price bands, actual
first-prime pools, and the original shifted hinge bound (5). -/
theorem capped_actual_adaptive_regular_second_maximum
    (σ η : ℝ) (sp : 0<σ) (su : σ≤1) (ep : 0<η) :
    ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (A : Finset ℕ) (z : ℕ→ℝ),
      A ⊆ window 0 M → A.Nonempty →
      (∀ p ∈ primesTo M, 0≤z p ∧ z p≤1) →
      0≤objective A (window s M) (cappedActualLoad M z) →
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (240:ℝ)^2*(log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let U := cappedAdaptiveU M A
      let κ := cappedAdaptiveKappa M A
      let S := (primesTo M).filter (fun p : ℕ => U<p ∧ κ<z p)
      ∃ E ⊆ S, reciprocalMass E≤η ∧
        ∀ (p r : ℕ) (L : List ℕ), p ∈ S\E →
          (∀ a ∈ L, a ∈ S\E ∧ a≤r) → p*L.prod*r≤M →
          z p+(L.map z).sum≤1+σ := by
  let C := cappedAdaptiveRankConstant
  have Cn : 0≤C := div_nonneg (by norm_num) (log_pos (by norm_num : (1:ℝ)<3/2)).le
  have en : 0<min η (1/8:ℝ) := lt_min ep (by norm_num)
  have dt : Tendsto (fun M : ℕ => log (log (M:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have et := tendsto_log_atTop.comp dt
  filter_upwards [dt.eventually_ge_atTop (1:ℝ),et.eventually_ge_atTop (8/σ),
    capped_actual_adaptive_regular_prefixes (min η (1/8:ℝ)) en,
    capped_eventual_regular_gap σ C sp Cn,capped_actual_adaptive_bank_geometry,
    capped_actual_adaptive_lower_scales 240 (by norm_num),
    capped_actual_adaptive_source_exceptions 1 zero_lt_one]
    with M d1 e8 pref gap geo scale budget
  intro s A z src ne pr good high low U κ S
  let B := cappedAdaptiveB M A
  let ell := cappedAdaptiveEll M A
  let lam := cappedAdaptiveLambda M A
  let P₀ := cappedAdaptivePZero M A
  let k := ⌈2/κ⌉₊
  let G (E : Finset ℕ) := S\E
  have low60 : (60:ℝ)^2*(log (log (log (M:ℝ))))^2≤cappedAdaptiveT M A :=
    (by nlinarith only [sq_nonneg (log (log (log (M:ℝ))))] :
      (60:ℝ)^2*(log (log (log (M:ℝ))))^2≤(240:ℝ)^2*(log (log (log (M:ℝ))))^2).trans low
  have low1 : (log (log (log (M:ℝ))))^2≤cappedAdaptiveT M A := by
    nlinarith only [low,sq_nonneg (log (log (log (M:ℝ))))]
  have Bp : 0<B := zero_lt_one.trans_le (d1.trans (le_max_right _ _))
  have lam0 : 0<lam := one_div_pos.mpr Bp
  obtain ⟨los,unit,E,sub,rare,pools⟩ := pref s A z src ne pr good high low60
  have P16 : 16≤P₀ := (geo A high low1 P₀ le_rfl).2.2.2.1
  have Pp : 0<P₀ := by linarith only [P16]
  obtain ⟨f240,_,_⟩ := scale A low
  have f1 : 1≤cappedAdaptiveF M A := (by norm_num : (1:ℝ)≤240).trans f240
  have ell1 : 1≤ell := f1.trans (min_le_left _ _)
  have ellp : 0<ell := zero_lt_one.trans_le ell1
  have ell8 : 8/σ≤ell := e8.trans (log_le_log (zero_lt_one.trans_le d1) (le_max_right _ _))
  have κp : 0<κ := one_div_pos.mpr (mul_pos ellp (zero_lt_one.trans_le f1))
  have κle : κ≤1/ell := one_div_le_one_div_of_le ellp
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left f1 ellp.le)
  have κ1 : κ≤1 := κle.trans ((div_le_one ellp).mpr ell1)
  have κσ : κ≤σ/8 := κle.trans (by
    apply (div_le_div_iff₀ ellp (by norm_num : (0:ℝ)<8)).mpr
    have := (div_le_iff₀ sp).mp ell8
    nlinarith only [this])
  have ru := (Nat.ceil_lt_add_one (show 0≤2/κ by positivity)).le
  change (k:ℝ)≤2/κ+1 at ru
  have roundK : ((k:ℝ)+1)*κ^2≤σ/2 := by
    have q := mul_le_mul_of_nonneg_right (add_le_add_right ru (1:ℝ)) (sq_nonneg κ)
    rw [show (2/κ+1+1)*κ^2=2*κ+2*κ^2 by field_simp [κp.ne']; ring] at q
    have sq := mul_le_mul_of_nonneg_right κ1 κp.le
    nlinarith only [q,sq,κσ]
  have highK : 2≤(k:ℝ)*κ := (div_le_iff₀ κp).mp (Nat.le_ceil _)
  have hinge := (budget s A z src ne pr high).2.2.2 good
  have gap' := gap A ne low
  have penalty : (∑ b ∈ window s M, max (cappedLoad (primesTo M)
        (fun p j => min (z p*(j:ℝ)) 1) b-1) 0) ≤ C*(A.card:ℝ)*B := hinge
  have gapK := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left penalty (show 0≤σ+2 by positivity))
    (Nat.cast_nonneg (α:=ℝ) k.factorial)).trans_lt (by
      change (k.factorial:ℝ)*(σ+2)*C*(A.card:ℝ)*B < σ*κ*((M:ℝ)/2)*(lam/2)^(k+1) at gap'
      convert gap' using 1 <;> ring)
  refine ⟨E,sub,rare.trans (min_le_left _ _),?_⟩
  intro p r L root rows fit
  have Ep : E⊆primesTo M := fun _ h => (mem_filter.mp (sub h)).1
  have Esig (a : ℕ) (ha : a∈E) : κ<z a := (mem_filter.mp (sub ha)).2.2
  have Gsig (a : ℕ) (ha : a∈G E) : κ<z a := (mem_filter.mp (mem_sdiff.mp ha).1).2.2
  have Gpos (a : ℕ) (ha : a∈G E) : 0<a := ((mem_filter.mp
    (mem_filter.mp (mem_sdiff.mp ha).1).1).2).pos
  by_cases empty : L=[]
  · subst L
    have zp := (pr p (mem_filter.mp (mem_sdiff.mp root).1).1).2
    simpa only [List.map_nil,List.sum_nil,add_zero] using zp.trans (by linarith only [sp] : (1:ℝ)≤1+σ)
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil L empty
  have r4 : 4≤r := by
    have ar : (a:ℝ)≤r := by exact_mod_cast (rows a ha).2
    have bb := (pools a (rows a ha).1).1
    exact_mod_cast (show (4:ℝ)≤r by linarith only [ar,bb,P16])
  exact capped_regular_second_maximum_arbitrary_list s M p r k (G E) E z κ lam P₀ σ L
    κp lam0 Pp sp unit r4 Ep Esig pr (rare.trans (min_le_right _ _)) root rows
    (fun p hp => (pools p hp).2) fit su highK Gsig Gpos los roundK gapK

end
end Erdos708
