import Erdos708.CappedActualLargeRareCharge
import Erdos708.CappedAdaptiveRareSurvivors

namespace Erdos708
open Finset Filter
/-- §9 large rare class: exact h,e bank capacities suffice. These banks
need not be disjoint; their overlaps are paid by the pointwise Delta
resource and count each exact full atom only once. -/
theorem capped_actual_adaptive_large_rare_charge_profiles (ε η : ℝ)
    (ep : 0 < ε) (eu : ε < 1) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*Real.log (M:ℝ) →
      (Real.log (Real.log (Real.log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let U := cappedAdaptiveU M A
      ∀ (s : ℕ) (T : Finset ℕ) (z : ℕ → ℝ) (κ : ℝ) (E : Finset ℕ)
        (e : ℕ → ℕ × ℕ) (H : Finset ℕ),
      (∀ p ∈ primesTo M, 0 ≤ z p) →
      let h := slowActualProfile U
      let X := fun b => (cappedActualSmallAtoms M U b).sum (cappedActualAtomPrice z)
      let S := fun b => cappedActualSignificantAtoms M U b κ z
      let cutoff := fun k : ℕ => Real.exp (Real.log ((M:ℝ)/k)/3)
      let B := fun b => cappedAssemblyLargeRareAtoms M U b κ (cutoff (h b)) z E
      let Y := fun b => X b+(S b).sum (cappedActualAtomPrice z)
      let Y₀ := fun b => X b+(S b\B b).sum (cappedActualAtomPrice z)
      let Δ := fun b => max (Y b-1) 0-max (Y₀ b-1) 0
      (∀ a ∈ T,
        h a ∈ H ∧ e a ∈ B a ∧ 0 < h a ∧ X a < 1 ∧
        h a*cappedActualAtomValue (e a) ≤ M ∧
        cappedAdaptivePZero M A ≤ (M:ℝ)/↑(h a*cappedActualAtomValue (e a)) ∧
        a ∈ cappedActualExactBank 0 M (h a*cappedActualAtomValue (e a)) U ∧
        max (Y a-2) 0 ≤ max (X a+cappedActualAtomPrice z (e a)-1) 0+η) →
      let I := (window s M).filter (fun b => X b < 1 ∧ h b ∈ H)
      (∑ a ∈ T, max (Y a-2) 0) ≤
        ((1+ε)/(1-ε))*(∑ b ∈ I, Δ b)+η*(T.card:ℝ) := by
  classical
  filter_upwards [capped_actual_adaptive_forbidden_bank_relative ε ep,
    capped_actual_adaptive_V_budget 1 zero_lt_one,eventually_ge_atTop (2:ℕ)] with M rel vol hm
  intro A scale fine U s T z κ E e H price h X S cutoff B Y Y₀ Δ rows I
  let w := cappedActualAtomPrice z
  let v := cappedActualAtomValue
  let key (a : ℕ) := (h a,e a)
  let J := T.image key
  let W (k : ℕ × (ℕ × ℕ)) := max (cappedActualLoad U z k.1 + w k.2-1) 0
  let bank (s : ℕ) (k : ℕ × (ℕ × ℕ)) := cappedActualExactBank s M (k.1*v k.2) U
  have bi (k : ℕ × (ℕ × ℕ)) (hk : k ∈ J) :
      k.2.1∈primesTo M ∧ U<k.2.1 ∧ 0<k.2.2 ∧ κ<w k.2 ∧
        (k.2.1∈E ∨ k.2.2≠1) ∧ cutoff k.1 < (v k.2:ℝ) ∧ 0<k.1 ∧
        (∀ p : ℕ, p.Prime → p ∣ k.1 → p ≤ U) := by
    obtain ⟨a,at',rfl⟩ := mem_image.mp hk
    have ra := (rows a at').2.1
    obtain ⟨sg,rar,big⟩ := mem_filter.mp ra
    obtain ⟨rough,signif⟩ := mem_filter.mp sg
    obtain ⟨atom,wide⟩ := mem_filter.mp rough
    obtain ⟨pm,jp,_⟩ := (mem_cappedActualAtoms M a (e a)).mp atom
    have old := (rows a at').2.2.2.2.2.2.1
    have ap := (mem_Ioc.mp (mem_filter.mp old).1).1
    exact ⟨pm,wide,jp,signif,rar,big,(rows a at').2.2.1,fun p pp pd =>
      Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ((slowActualProfile_spec U a ap).2.2.1 p pp pd)).1)⟩
  have um : U ≤ M := by
    have mp : (0:ℝ) < M := Nat.cast_pos.mpr (by omega)
    have lp : 0 < Real.log (M:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < M by omega))
    have vl := (div_le_one lp).mp (vol A scale)
    have ff : (U:ℝ) ≤ Real.exp (Real.log (M:ℝ)) :=
      (Nat.floor_le (Real.exp_pos (cappedAdaptiveV M A)).le).trans (Real.exp_le_exp.mpr vl)
    rw [Real.exp_log mp] at ff
    exact_mod_cast ff
  have eqX (b : ℕ) (bp : 0 < b) : X b = cappedActualLoad U z (h b) :=
    capped_actual_profile_small_load M U b (h b) z um bp
      (slowActualProfile_spec U b bp).2.1 (slowActualProfile_spec U b bp).2.2.2
  have inside (k : ℕ × (ℕ × ℕ)) (hk : k ∈ J) (b : ℕ) (hb : b ∈ bank s k) :
      b ∈ I ∧ k.1 = h b ∧ k.2 ∈ B b := by
    obtain ⟨pm,wide,jp,signif,rar,big,hp,smooth⟩ := bi k hk
    have eq := capped_actual_exact_bank_profile_root {k.2} k.2 s M k.1 U b hp smooth
      (by intro a ha; rw [mem_singleton.mp ha]; exact ⟨(mem_filter.mp pm).2,wide⟩)
      (mem_singleton_self _) jp (by intro a ha d hd _; rw [mem_singleton.mp ha,mem_singleton.mp hd])
      (by simpa only [prod_singleton] using hb)
    have bw := (mem_filter.mp hb).1
    have bp : 0 < b := by have := (mem_Ioc.mp bw).1; omega
    refine ⟨mem_filter.mpr ⟨bw,?_,?_⟩,eq.1.symm,?_⟩
    · have hu : cappedActualLoad U z k.1 < 1 := by
        obtain ⟨a,at',rfl⟩ := mem_image.mp hk
        have ap := (mem_Ioc.mp (mem_filter.mp (rows a at').2.2.2.2.2.2.1).1).1
        exact (eqX a ap).symm ▸ (rows a at').2.2.2.1
      have eh : h b = k.1 := eq.1
      rwa [eqX b bp,eh]
    · obtain ⟨a,at',rfl⟩ := mem_image.mp hk
      have eh : h b = h a := eq.1
      rw [eh]
      exact (rows a at').1
    · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
        ⟨(mem_cappedActualAtoms M b k.2).mpr ⟨pm,jp,eq.2⟩,wide⟩,signif⟩,rar,?_⟩
      have eh : h b = k.1 := eq.1
      rwa [eh]
  have sourceCharge (a : ℕ) (ha : a ∈ T) :
      max (Y a-2) 0 ≤ W (key a)+η := by
    have ap := (mem_Ioc.mp (mem_filter.mp (rows a ha).2.2.2.2.2.2.1).1).1
    simpa only [W,key,← eqX a ap] using (rows a ha).2.2.2.2.2.2.2
  have cmp (k : ℕ × (ℕ × ℕ)) (hk : k ∈ J) :
      ((T.filter (fun a => key a = k)).card:ℝ) ≤ ((1+ε)/(1-ε))*
        ((bank s k).card:ℝ) := by
    obtain ⟨a,at',rfl⟩ := mem_image.mp hk
    let d := h a*v (e a)
    have dpos : 0 < d := Nat.mul_pos (rows a at').2.2.1
      (pow_pos (mem_filter.mp (bi (key a) hk).1).2.pos _)
    have dM : d ≤ M := (rows a at').2.2.2.2.1
    have len : cappedAdaptivePZero M A ≤ (M:ℝ)/d := (rows a at').2.2.2.2.2.1
    have target := rel A scale fine s d ∅ dpos dM len (by simp) (by simp; positivity)
    have zero := rel A scale fine 0 d ∅ dpos dM len (by simp) (by simp; positivity)
    simp at target zero
    have sub : T.filter (fun b => key b = key a) ⊆ bank 0 (key a) := by
      intro b bt
      obtain ⟨bt',eq⟩ := mem_filter.mp bt
      have be := (rows b bt').2.2.2.2.2.2.1
      change b ∈ bank 0 (key b) at be
      rwa [eq] at be
    have c0 : (((T.filter (fun b => key b = key a)).card):ℝ) ≤ ((bank 0 (key a)).card:ℝ) :=
      Nat.cast_le.mpr (card_le_card sub)
    apply c0.trans (zero.2.trans ?_)
    let Ref := ((M:ℝ)/d)*∏ p ∈ primesTo U, (1-1/(p:ℝ))
    have tgt : (1-ε)*Ref ≤ ((bank s (key a)).card:ℝ) := by simpa only [Ref,bank,key,d,U,one_div] using target.1
    have ht := mul_le_mul_of_nonneg_left tgt (show 0 ≤ 1+ε by positivity)
    apply le_of_mul_le_mul_right _ (sub_pos.mpr eu)
    calc
      _ = ((1+ε)*Ref)*(1-ε) := by simp only [Ref,U,one_div]
      _ = (1+ε)*((1-ε)*Ref) := by ring
      _ ≤ (1+ε)*((bank s (key a)).card:ℝ) := ht
      _ = _ := by field_simp [show 1-ε ≠ 0 by linarith]
  have pay : (∑ k ∈ J, W k*((bank s k).card:ℝ)) ≤ ∑ b ∈ I, Δ b := by
    have point (b : ℕ) (hb : b ∈ I) :
        (∑ k ∈ J.filter (fun k => b ∈ bank s k), W k) ≤ Δ b := by
      let Q := J.filter (fun k => b ∈ bank s k)
      have hd (k : ℕ × (ℕ × ℕ)) (hk : k ∈ Q) :=
        inside k (mem_filter.mp hk).1 b (mem_filter.mp hk).2
      have bi' : Set.InjOn Prod.snd (↑Q : Set (ℕ × (ℕ × ℕ))) := by
        intro k hk l hl eq
        exact Prod.ext ((hd k hk).2.1.trans (hd l hl).2.1.symm) eq
      have img : Q.image Prod.snd ⊆ B b := by
        intro a ha
        obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
        exact (hd k hk).2.2
      have bp : 0 < b := by have := (mem_Ioc.mp (mem_filter.mp hb).1).1; omega
      let f (a : ℕ × ℕ) := max (X b+w a-1) 0
      calc
        _ = ∑ k ∈ Q, f k.2 := by
          apply sum_congr rfl
          intro k hk
          change max (cappedActualLoad U z k.1 + w k.2-1) 0 = _
          rw [(hd k hk).2.1,← eqX b bp]
        _ = ∑ a ∈ Q.image Prod.snd, f a := (sum_image bi').symm
        _ ≤ ∑ a ∈ B b, f a := sum_le_sum_of_subset_of_nonneg img (fun _ _ _ => le_max_right _ _)
        _ ≤ Δ b := capped_actual_large_rare_resource M U b κ (cutoff (h b)) z E price (mem_filter.mp hb).2.1.le
    have flatten : ∑ k ∈ J, W k*((bank s k).card:ℝ) =
        ∑ b ∈ I, ∑ k ∈ J.filter (fun k => b ∈ bank s k), W k := by
      calc
        _ = ∑ k ∈ J, ∑ b ∈ bank s k, W k := by simp [mul_comm]
        _ = ∑ k ∈ J, ∑ b ∈ I, if b ∈ bank s k then W k else 0 := by
          apply sum_congr rfl
          intro k hk
          rw [← sum_filter]
          congr 1
          ext b
          exact ⟨fun hb => mem_filter.mpr ⟨(inside k hk b hb).1,hb⟩,fun hb => (mem_filter.mp hb).2⟩
        _ = _ := by rw [sum_comm]; simp only [sum_filter]
    rw [flatten]
    exact sum_le_sum point
  have mapped (a : ℕ) (ha : a ∈ T) : key a ∈ J := mem_image_of_mem _ ha
  have src : (∑ a ∈ T, W (key a)) ≤ ((1+ε)/(1-ε))*(∑ b ∈ I, Δ b) := by
    rw [← sum_fiberwise_of_maps_to mapped]
    have Kp : 0 ≤ (1+ε)/(1-ε) := div_nonneg (by positivity) (sub_nonneg.mpr eu.le)
    calc
      _ = ∑ k ∈ J, W k*((T.filter (fun a => key a = k)).card:ℝ) := by
        apply sum_congr rfl
        intro k hk
        calc
          _ = ∑ _a ∈ T.filter (fun a => key a = k), W k := by
            apply sum_congr rfl
            intro a ha
            rw [(mem_filter.mp ha).2]
          _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ k ∈ J, W k*(((1+ε)/(1-ε))*((bank s k).card:ℝ)) :=
        sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (cmp k hk) (le_max_right _ _))
      _ = ((1+ε)/(1-ε))*(∑ k ∈ J, W k*((bank s k).card:ℝ)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k hk
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left pay Kp
  calc
    _ ≤ ∑ a ∈ T, (W (key a)+η) := sum_le_sum sourceCharge
    _ = (∑ a ∈ T, W (key a))+η*(T.card:ℝ) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (T.card:ℝ)]
    _ ≤ _ := add_le_add_right src _


/-- §9 large rare payment on a fixed retained actual h-profile. Its input
rows are exactly the large-rare subclass of the §8 survivors. -/
theorem capped_actual_adaptive_large_rare_fixed_profile (δ ε τ : ℝ)
    (dp : 0 < δ) (ep : 0 < ε) (eu : ε < 1) (tn : 0 ≤ τ) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*Real.log (M:ℝ) →
      (Real.log (Real.log (Real.log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let U := cappedAdaptiveU M A
      let κ := cappedAdaptiveKappa M A
      ∀ (s h₀ : ℕ) (T : Finset ℕ) (z : ℕ → ℝ) (E : Finset ℕ),
      (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) →
      let P := (primesTo M).filter (fun p : ℕ => U<p ∧ κ<z p)
      (∀ p r : ℕ, ∀ L : List ℕ, p ∈ P\E → (∀ q ∈ L, q ∈ P\E ∧ q ≤ r) →
        p*L.prod*r≤M → z p+(L.map z).sum≤1+τ) →
      T ⊆ window 0 M →
      (M:ℝ)^(1/5:ℝ) ≤ (M:ℝ)/h₀ →
      let c := cappedActualLoad M z h₀
      c < 1 →
      let cutoff := Real.exp (Real.log ((M:ℝ)/h₀)/3)
      let S := fun b => cappedActualSignificantAtoms M U b κ z
      let R := fun b => cappedAssemblyLargeRareAtoms M U b κ cutoff z E
      let w := cappedActualAtomPrice z
      let Y := fun b => c+(S b).sum w
      let Y₀ := fun b => c+(S b\R b).sum w
      let Δ := fun b => max (Y b-1) 0-max (Y₀ b-1) 0
      (∀ a ∈ T, slowActualProfile U a = h₀ ∧ (R a).Nonempty ∧
        ¬cappedActualRareBad M U a κ (δ/4) z E ∧
        ((S a).filter (fun u => u.1 ∈ E ∨ u.2 ≠ 1)).card≤1 ∧
        U^4200≤(cappedActualExternalAtoms M U a\S a).prod cappedActualAtomValue ∧
        2+δ/2<Y a) →
      let I := (window s M).filter (fun b => slowActualProfile U b = h₀)
      (∑ a ∈ T, max (Y a-2) 0) ≤
        ((1+ε)/(1-ε))*(∑ b ∈ I, Δ b)+τ*(T.card:ℝ) := by
  classical
  filter_upwards [capped_actual_adaptive_large_rare_charge_profiles ε τ ep eu,
    capped_actual_adaptive_bank_geometry,capped_actual_adaptive_V_budget 1 zero_lt_one,
    capped_actual_adaptive_lower_scales 1 le_rfl,eventually_ge_atTop (2:ℕ)]
    with M pay geo vol scale hm
  intro A range lower U κ s h₀ T z E price P second src nle c cl cutoff S R w Y Y₀ Δ rows I
  have up : 0 < U := by
    have := (geo A range lower (cappedAdaptivePZero M A) le_rfl).1
    omega
  have mr : (0:ℝ) < M := Nat.cast_pos.mpr (by omega)
  have lp : 0 < Real.log (M:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < M by omega))
  have Vle : cappedAdaptiveV M A ≤ Real.log (M:ℝ) := (div_le_one lp).mp (vol A range)
  have um : U ≤ M := by
    have le : (U:ℝ) ≤ Real.exp (Real.log (M:ℝ)) :=
      (Nat.floor_le (Real.exp_pos (cappedAdaptiveV M A)).le).trans (Real.exp_le_exp.mpr Vle)
    rw [Real.exp_log mr] at le
    exact_mod_cast le
  have low1 : (1:ℝ)^2*(Real.log (Real.log (Real.log (M:ℝ))))^2 ≤ cappedAdaptiveT M A := by simpa using lower
  obtain ⟨f1,_,_⟩ := scale A low1
  have ell21 := (geo A range lower (cappedAdaptivePZero M A) le_rfl).2.2.1
  have expSmall : κ/4 ≤ (1/10:ℝ) := by
    have ef : (21:ℝ) ≤ cappedAdaptiveEll M A*cappedAdaptiveF M A :=
      (by
        have hh := mul_le_mul ell21 f1 zero_le_one (show 0≤cappedAdaptiveEll M A by linarith)
        simpa only [mul_one] using hh)
    change (1/(cappedAdaptiveEll M A*cappedAdaptiveF M A))/4 ≤ _
    have rr := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<21) ef
    linarith
  have pz : cappedAdaptivePZero M A ≤ Real.sqrt ((M:ℝ)/h₀) := by
    have le : cappedAdaptivePZero M A ≤ (M:ℝ)^(1/10:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤M by omega)) expSmall
    refine le.trans ((Real.le_sqrt (Real.rpow_nonneg mr.le _) (by positivity)).mpr ?_)
    rw [pow_two,← Real.rpow_add mr,show (1/10:ℝ)+1/10=1/5 by norm_num]
    exact nle
  let e (a : ℕ) : ℕ × ℕ := if ha : a ∈ T then (rows a ha).2.1.choose else (0,0)
  have er (a : ℕ) (ha : a ∈ T) : e a ∈ R a := by
    simpa only [e,dif_pos ha] using (rows a ha).2.1.choose_spec
  let h := slowActualProfile U
  let X (b : ℕ) := (cappedActualSmallAtoms M U b).sum w
  have small (b : ℕ) (bp : 0<b) (hb : h b=h₀) : X b = c := by
    obtain ⟨_,divs,_,clean⟩ := slowActualProfile_spec U b bp
    change (cappedActualSmallAtoms M U b).sum (cappedActualAtomPrice z) = cappedActualLoad M z h₀
    rw [capped_actual_profile_small_load M U b (h b) z um bp divs clean,← hb]
    change cappedActualLoad U z (slowActualProfile U b) = cappedActualLoad M z (slowActualProfile U b)
    rw [capped_actual_profile_eq_smooth U b bp]
    exact (capped_actual_smooth_profile_load_equal M U b um z).symm
  have ret := pay A range lower s T z κ E e {h₀} (fun p hp => (price p hp).1)
  have whole := ret (by
    intro a at'
    have ar := rows a at'
    have eq : h a = h₀ := ar.1
    have ap := (mem_Ioc.mp (src at')).1
    have xs := small a ap eq
    have large : e a ∈ cappedAssemblyLargeRareAtoms M U a κ
        (Real.exp (Real.log ((M:ℝ)/(h a:ℝ))/3)) z E := by
      rw [eq]
      exact er a at'
    have row := capped_actual_large_rare_row_actual M U a κ τ (δ/4) (cappedAdaptivePZero M A)
      z E (e a) (src at') up (by positivity) tn (fun q hp => (price q hp).2)
      (xs.trans_lt cl) (by change 2+δ/4 < X a+(S a).sum w; rw [xs]; change 2+δ/4 < Y a; linarith [ar.2.2.2.2.2])
      large ar.2.2.2.1 ar.2.2.2.2.1 (by change cappedAdaptivePZero M A ≤ Real.sqrt ((M:ℝ)/(h a:ℝ)); rwa [eq])
      (by
        intro D ds q qd reg ld
        apply lt_of_not_ge
        intro geom
        apply ar.2.2.1
        refine Or.inr ⟨e a,D,q,(mem_filter.mp large).1,(mem_filter.mp large).2.1,ds,qd,reg,?_,geom⟩
        change 1+δ/4 ≤ cappedActualLoad M z (h a)+D.sum w
        rw [eq]
        change 1+δ/4 ≤ c+D.sum w
        rw [← xs]
        exact ld)
      (by
        intro p r L pm pu pk pe data cap
        exact second p r L (mem_sdiff.mpr ⟨mem_filter.mpr ⟨pm,pu,pk⟩,pe⟩)
          (fun q hq => by
            obtain ⟨qm,qu,qk,qe,qr⟩ := data q hq
            exact ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨qm,qu,qk⟩,qe⟩,qr⟩) cap)
    exact ⟨mem_singleton.mpr eq,large,row.1,xs.trans_lt cl,row.2⟩)
  let J := (window s M).filter (fun b => X b<1 ∧ h b ∈ ({h₀}:Finset ℕ))
  have IJ : J = I := by
    ext b
    constructor
    · intro hb
      exact mem_filter.mpr ⟨(mem_filter.mp hb).1,mem_singleton.mp (mem_filter.mp hb).2.2⟩
    · intro hb
      obtain ⟨bw,he⟩ := mem_filter.mp hb
      have bp : 0<b := by have := (mem_Ioc.mp bw).1; omega
      exact mem_filter.mpr ⟨bw,(small b bp he).trans_lt cl,mem_singleton.mpr he⟩
  let dep (b : ℕ) := cappedAssemblyLargeRareAtoms M U b κ
    (Real.exp (Real.log ((M:ℝ)/(h b:ℝ))/3)) z E
  let Δ' (b : ℕ) := max (X b+(S b).sum w-1) 0-max (X b+(S b\dep b).sum w-1) 0
  change (∑ a ∈ T,max (X a+(S a).sum w-2) 0) ≤
    ((1+ε)/(1-ε))*(∑ b ∈ J, Δ' b)+τ*(T.card:ℝ) at whole
  have srcEq : (∑ a ∈ T,max (X a+(S a).sum w-2) 0) = ∑ a ∈ T,max (Y a-2) 0 := by
    apply sum_congr rfl
    intro a ha
    rw [small a (mem_Ioc.mp (src ha)).1 (rows a ha).1]
  have tarEq : (∑ b ∈ J, Δ' b) = ∑ b ∈ I, Δ b := by
    rw [IJ]
    apply sum_congr rfl
    intro b hb
    obtain ⟨bw,he⟩ := mem_filter.mp hb
    have bp : 0<b := by have := (mem_Ioc.mp bw).1; omega
    dsimp only [Δ',dep,Δ,Y,Y₀,R,cutoff]
    rw [small b bp he,show h b=h₀ from he]
  rwa [srcEq,tarEq] at whole


end Erdos708

