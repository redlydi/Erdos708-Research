import Erdos708.CappedAdaptivePoolExclusion

namespace Erdos708
open Finset Filter Real
noncomputable section

/-- Finite initial segments in each price band, after the small
significant pool has been paid by the separate exclusion. -/
theorem capped_prime_pool_regular_split (M : ℕ) (z : ℕ → ℝ)
    (U P₀ κ lam δ : ℝ) (pp : 0<P₀) (kp : 0<κ) (lp : 0<lam)
    (price : ∀ p ∈ primesTo M, 0≤z p ∧ z p≤1) :
    let S := (primesTo M).filter (fun p : ℕ => U < (p:ℝ) ∧ κ < z p)
    reciprocalMass (S.filter (fun p : ℕ => (p:ℝ)≤P₀)) < δ →
    ∃ E ⊆ S, reciprocalMass E < δ + (⌊1/κ^2⌋₊+1 : ℕ)*(lam+1/P₀) ∧
      ∀ p ∈ S \ E, P₀ < (p:ℝ) ∧ ∀ D : Finset ℕ,
        ∃ Q ⊆ E \ D, lam - (D.card:ℝ)*(1/P₀) ≤ reciprocalMass Q ∧
          reciprocalMass Q ≤ lam+1/P₀ ∧
          ∀ q ∈ Q, P₀ < (q:ℝ) ∧ q < p ∧ |z q-z p| ≤ κ^2 := by
  intro S small
  obtain ⟨E,es,mass,pools⟩ := slow_rare_regular_split S z P₀ lam (κ^2) pp lp
    (by positivity) (fun p hp => price p (mem_filter.mp hp).1)
  refine ⟨E,es,by linarith only [mass,small],?_⟩
  intro p hp
  obtain ⟨big,Q,qe,lo,hi,prop⟩ := pools p hp
  refine ⟨big,?_⟩
  intro D
  refine ⟨Q \ D,fun _ h => mem_sdiff.mpr ⟨qe (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩,?_,?_,
    fun q hq => prop q (mem_sdiff.mp hq).1⟩
  · have lost : reciprocalMass (Q ∩ D) ≤ (D.card:ℝ)*(1/P₀) := by
      unfold reciprocalMass
      calc
        _ ≤ ∑ _q ∈ Q ∩ D, 1/P₀ := sum_le_sum fun q hq =>
          by simpa [one_div] using one_div_le_one_div_of_le pp (prop q (mem_inter.mp hq).1).1.le
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (show Q ∩ D ⊆ D from fun _ h => (mem_inter.mp h).2))) (by positivity)
    have split : reciprocalMass (Q \ D) + reciprocalMass (Q ∩ D) = reciprocalMass Q := by
      unfold reciprocalMass
      have dis : Disjoint (Q \ D) (Q ∩ D) := disjoint_left.mpr fun _ a b =>
        (mem_sdiff.mp a).2 (mem_inter.mp b).2
      have eq : (Q \ D) ∪ (Q ∩ D) = Q := by
        ext q
        simp only [mem_union,mem_sdiff,mem_inter]
        tauto
      rw [← sum_union dis,eq]
    linarith
  · apply le_trans _ hi
    unfold reciprocalMass
    exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_sdiff.mp h).1) (fun _ _ _ => by positivity)

/-- The actual price-band prefixes have small reciprocal mass and
remain large enough after deleting up to the tested rank. -/
theorem capped_actual_adaptive_regular_prefixes (η : ℝ) (ep : 0<η) :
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
      ∃ E ⊆ S, reciprocalMass E ≤ η ∧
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
  exact ⟨loss,lam1,E,sub,massEta,pools⟩

end
end Erdos708
