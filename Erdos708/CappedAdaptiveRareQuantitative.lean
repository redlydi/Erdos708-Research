import Erdos708.CappedAdaptiveRegularSecond
namespace Erdos708
open Finset Filter Real
noncomputable section
/-- The actual price-band prefixes have small reciprocal mass and
remain large enough after deleting up to the tested rank. -/
theorem capped_actual_adaptive_regular_prefixes_quantitative (η : ℝ) (ep : 0<η) :
    ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (A : Finset ℕ) (z : ℕ→ℝ),
      A ⊆ window 0 M → A.Nonempty →
      (∀ p ∈ primesTo M, 0≤z p ∧ z p≤1) →
      0≤objective A (window s M) (cappedActualLoad M z) →
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (60:ℝ)^2*(log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let U := cappedAdaptiveU M A
      let κ := cappedAdaptiveKappa M A
      let lam := cappedAdaptiveLambda M A
      let P₀ := cappedAdaptivePZero M A
      let k := ⌈2/κ⌉₊
      let S := (primesTo M).filter (fun p : ℕ => U<p ∧ κ<z p)
      (k:ℝ)*(1/P₀)≤lam/2 ∧ lam/2≤1 ∧
      ∃ E ⊆ S, reciprocalMass E ≤ min η (5*(cappedAdaptiveEll M A)^4/(cappedAdaptiveB M A)) ∧
        ∀ p ∈ S \ E, P₀ < (p:ℝ) ∧ ∀ D : Finset ℕ,
          ∃ Q ⊆ E \ D, lam - (D.card:ℝ)*(1/P₀) ≤ reciprocalMass Q ∧
            reciprocalMass Q ≤ lam+1/P₀ ∧
            ∀ q ∈ Q, P₀ < (q:ℝ) ∧ q < p ∧ |z q-z p| ≤ κ^2 := by
  have lt : Tendsto (fun M : ℕ => log (M:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have dt := tendsto_log_atTop.comp lt
  have small := (isLittleO_log_rpow_rpow_atTop 4 (show (0:ℝ)<1 by norm_num)).bound
    (show (0:ℝ)<η/5 by positivity)
  have st := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ)<1 by norm_num)).bound
    (show (0:ℝ)<1/12 by norm_num)
  obtain ⟨N,hn⟩ := eventually_atTop.mp small
  filter_upwards [lt.eventually_ge_atTop (2:ℝ),dt.eventually_ge_atTop (max 20 N),
    lt.eventually st,capped_actual_adaptive_scales,capped_actual_adaptive_bank_geometry,
    capped_actual_adaptive_lower_scales 60 (by norm_num),
    capped_eventual_prime_pool_speed 60 (by norm_num),
    capped_actual_adaptive_small_prime_exclusion (1/2) (by norm_num)] with M l2 dl skip sc geo lower speed sm
  intro s A z src ne pr good high low U κ lam P₀ k S
  let B := cappedAdaptiveB M A
  let L := log (M:ℝ)
  let D := log L
  let ell := cappedAdaptiveEll M A
  let V := cappedAdaptiveV M A
  have Lp : 0<L := (by norm_num : (0:ℝ)<2).trans_le l2
  change max 20 N≤D at dl
  have d20 : 20≤D := (le_max_left _ _).trans dl
  have Dp : 0<D := (by norm_num : (0:ℝ)<20).trans_le d20
  have Dle : D≤L := by linarith only [log_le_sub_one_of_pos Lp]
  have db : D≤B := le_max_right _ _
  have Bp : 0<B := Dp.trans_le db
  have B1 : 1≤B := by linarith only [d20,db]
  have Bl : B≤L := max_le (high.trans (by linarith only [Lp])) Dle
  have ellD : ell≤D := log_le_log Bp Bl
  obtain ⟨f60,κlo,_⟩ := lower A low
  have ell60 : 60≤ell := f60.trans (min_le_left _ _)
  have ell1 : 1≤ell := (by norm_num : (1:ℝ)≤60).trans ell60
  have ellp : 0<ell := zero_lt_one.trans_le ell1
  have κp : 0<κ := div_pos zero_lt_one (mul_pos ellp ((by norm_num : (0:ℝ)<60).trans_le f60))
  have lam0 : 0<lam := one_div_pos.mpr Bp
  have low1 : (log (log (log (M:ℝ))))^2≤cappedAdaptiveT M A := by
    nlinarith only [low,sq_nonneg (log (log (log (M:ℝ))))]
  have up : L^2/2 ≤ (U:ℝ) := by
    have low := (sc A high).1
    have close := (Nat.lt_floor_add_one (exp V)).le
    change exp V≤(U:ℝ)+1 at close
    nlinarith only [low,close,l2,sq_nonneg (L-2)]
  obtain ⟨_,_,_,p16,_,compare,sq⟩ := geo A high low1 P₀ le_rfl
  have Ppos : 0<P₀ := by linarith only [p16]
  have UP : (U:ℝ)≤P₀ := compare.trans (sq.trans (by
    apply sqrt_le_iff.mpr
    exact ⟨Ppos.le,by nlinarith only [p16,sq_nonneg (P₀-1)]⟩))
  have inv : 1/P₀≤lam := one_div_le_one_div_of_le Bp
    ((Bl.trans (by nlinarith only [l2,sq_nonneg (L-1)])).trans (up.trans UP))
  have lam1 : lam/2≤1 := (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    ((one_div_le_one_div_of_le zero_lt_one B1).trans (by norm_num))
  obtain ⟨_,kr,_,_⟩ := speed A low
  have κbound : 1/κ≤ell^2 := by
    have m := (div_le_iff₀ (sq_pos_of_pos ellp)).mp κlo
    exact (div_le_iff₀ κp).mpr (by simpa only [mul_comm] using m)
  have bands : ((⌊1/κ^2⌋₊+1:ℕ):ℝ)≤ell^4+1 := by
    have sq := pow_le_pow_left₀ (one_div_pos.mpr κp).le κbound 2
    rw [div_pow,one_pow,← pow_mul] at sq
    simpa only [Nat.cast_add,Nat.cast_one] using
      add_le_add_right ((Nat.floor_le (show 0≤1/κ^2 by positivity)).trans (by simpa using sq)) 1
  have D2 : D^2≤(1/12:ℝ)*L := by
    change ‖D^(2:ℝ)‖ ≤ (1/12:ℝ)*‖L^(1:ℝ)‖ at skip
    simpa only [rpow_two,rpow_one,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg D),abs_of_pos Lp] using skip
  have kL : (k:ℝ)≤L/4 := by
    have b := pow_le_pow_left₀ ellp.le ellD 2
    change (k:ℝ)≤3*ell^2 at kr
    linarith only [kr,b,D2]
  have loss : (k:ℝ)*(1/P₀)≤lam/2 := by
    change (k:ℝ)*(1/P₀)≤(1/B)/2
    have bound := mul_le_mul kL Bl Bp.le (by positivity : 0≤L/4)
    apply (le_div_iff₀ (show (0:ℝ)<2 by norm_num)).mpr
    rw [mul_assoc,show 1/P₀*2=2/P₀ by ring,← mul_div_assoc]
    apply (div_le_div_iff₀ Ppos Bp).mpr
    nlinarith only [bound,up.trans UP]
  have smP : reciprocalMass (S.filter (fun p : ℕ => (p:ℝ)≤P₀)) < lam := by
    have b := (sm s A z src ne pr good high low).2
    have eq : S.filter (fun p : ℕ => (p:ℝ)≤P₀) =
        (primesTo M).filter (fun p : ℕ => U<p ∧ (p:ℝ)≤P₀ ∧ κ<z p) := by
      ext p
      simp only [S,mem_filter]
      tauto
    rw [eq]
    apply (lt_div_iff₀ Bp).mpr
    rw [mul_comm]
    exact lt_of_le_of_lt b (by norm_num)
  have rPrice : (primesTo M).filter (fun p : ℕ => (U:ℝ)<p ∧ κ<z p) = S := by
    ext p
    simp only [S,mem_filter,Nat.cast_lt]
  have result := capped_prime_pool_regular_split M z U P₀ κ lam lam Ppos κp lam0 pr
  rw [rPrice] at result
  obtain ⟨E,sub,mass,pools⟩ := result smP
  have e4 : (1:ℝ)≤ell^4 := one_le_pow₀ ell1
  have massH : reciprocalMass E≤5*ell^4/B := by
    have b := mul_le_mul bands (add_le_add_left inv lam) (by positivity)
      (by linarith only [e4])
    have e : lam+(ell^4+1)*(lam+lam)≤5*ell^4/B := by
      change 1/B+(ell^4+1)*(1/B+1/B)≤5*ell^4/B
      apply (le_div_iff₀ Bp).mpr
      field_simp [Bp.ne']
      nlinarith only [e4]
    exact mass.le.trans ((add_le_add_left b lam).trans e)
  have big := hn B (((le_max_right _ _).trans dl).trans db)
  have e4small : ell^4≤(η/5)*B := by
    change ‖ell^(4:ℝ)‖ ≤ (η/5)*‖B^(1:ℝ)‖ at big
    rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,rpow_natCast,rpow_one,
      Real.norm_of_nonneg (pow_nonneg ellp.le _),Real.norm_of_nonneg Bp.le] at big
    exact big
  have massEta : reciprocalMass E≤η := massH.trans ((div_le_iff₀ Bp).mpr (by linarith only [e4small]))
  exact ⟨loss,lam1,E,sub,le_min massEta massH,pools⟩

end
end Erdos708
namespace Erdos708
open Finset Filter Real
noncomputable section

/-- Predecessor (12), using actual adaptive price bands, actual
first-prime pools, and the original shifted hinge bound (5). -/
theorem capped_actual_adaptive_regular_second_maximum_quantitative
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
      ∃ E ⊆ S, reciprocalMass E≤min η (5*(cappedAdaptiveEll M A)^4/(cappedAdaptiveB M A)) ∧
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
    capped_actual_adaptive_regular_prefixes_quantitative (min η (1/8:ℝ)) en,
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
  refine ⟨E,sub,le_min ((rare.trans (min_le_left _ _)).trans (min_le_left _ _)) (rare.trans (min_le_right _ _)),?_⟩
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
    κp lam0 Pp sp unit r4 Ep Esig pr ((rare.trans (min_le_left _ _)).trans (min_le_right _ _)) root rows
    (fun p hp => (pools p hp).2) fit su highK Gsig Gpos los roundK gapK

end
end Erdos708
