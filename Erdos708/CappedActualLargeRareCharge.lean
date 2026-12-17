import Erdos708.CappedActualAssembly
import Erdos708.CappedActualRootCredit
import Erdos708.CappedAdaptiveRelativeBanks

namespace Erdos708
open Finset Filter

/-- §9 large rare class: the §8 regular-anchor exclusion gives the
complement inequality. The full regular list then meets (12) with r=e. -/
theorem capped_actual_large_rare_row_bound
    (M h e : ℕ) (G : Finset ℕ) (z : ℕ → ℝ) (s w η : ℝ)
    (hp : 0 < h) (sp : s < 1) (wn : w ≤ 1) (en : 0 ≤ η)
    (over : 2 < s+w+G.sum z)
    (regular : ∀ p ∈ G, 0 < p)
    (capacity : h*e*G.prod id ≤ M) (large : M < h*e^3)
    (exclusion : ∀ p ∈ G, (∀ q ∈ G, q ≤ p) → e < (G.erase p).prod id)
    (second : ∀ p ∈ G, ∀ (r : ℕ) (L : List ℕ),
      (∀ a ∈ L, a ∈ G ∧ a ≤ r) → p*L.prod*r ≤ M →
      z p+(L.map z).sum ≤ 1+η) :
    h*e^2 ≤ M ∧ max (s+w+G.sum z-2) 0 ≤ max (s+w-1) 0+η := by
  classical
  have ne : G.Nonempty := by
    by_contra ht
    rw [not_nonempty_iff_eq_empty.mp ht,sum_empty] at over
    linarith
  obtain ⟨p,hpG,maxp⟩ := exists_max_image G id ne
  let L := (G.erase p).toList
  have eqd₀ : p*(G.erase p).prod id = G.prod id := by
    simpa only [id,insert_erase hpG] using
      (prod_insert (f := id) (not_mem_erase p G)).symm
  have eqL : L.prod = (G.erase p).prod id := by simp [L]
  have eqd : p*L.prod = G.prod id := by rw [eqL,eqd₀]
  have eql : z p+(L.map z).sum = G.sum z := by
    rw [show (L.map z).sum = (G.erase p).sum z by simp [L],
      ← sum_insert (not_mem_erase _ _),insert_erase hpG]
  have eL : e ≤ L.prod := by rw [eqL]; exact (exclusion p hpG maxp).le
  have le1 : e*e ≤ e*(p*L.prod) := Nat.mul_le_mul_left _
    (eL.trans (by simpa using Nat.mul_le_mul_right L.prod (regular p hpG)))
  have cap : h*e^2 ≤ M := by
    rw [mul_assoc] at capacity
    rw [pow_two]
    exact (Nat.mul_le_mul_left _ (eqd ▸ le1)).trans capacity
  have pe : p < e := by
    apply lt_of_not_ge
    intro hpe
    have le2 : h*e^3 ≤ h*e*G.prod id := by
      rw [← eqd, ← mul_assoc, pow_succ, pow_two]
      have h' := Nat.mul_le_mul (Nat.mul_le_mul_left h (Nat.mul_le_mul_left e hpe)) eL
      simpa [mul_assoc, mul_comm, mul_left_comm] using h'
    exact (not_le_of_gt large) (le2.trans capacity)
  have he : p*L.prod*e ≤ M := by
    rw [eqd]
    exact (Nat.le_mul_of_pos_left _ hp).trans (by simpa [mul_assoc,mul_comm,mul_left_comm] using capacity)
  have load : G.sum z ≤ 1+η := by
    rw [← eql]
    exact second p hpG e L (by
      intro q hq
      have qG := mem_of_mem_erase (mem_toList.mp hq)
      exact ⟨qG, (maxp q qG).trans pe.le⟩) he
  refine ⟨cap,max_le ?_ (by positivity)⟩
  linarith [le_max_left (s+w-1) (0:ℝ)]


/-- §9 large rare class: exact h,e bank capacities suffice. These banks
need not be disjoint; their overlaps are paid by the pointwise Delta
resource and count each exact full atom only once. -/
theorem capped_actual_adaptive_large_rare_charge (ε η : ℝ)
    (ep : 0 < ε) (eu : ε < 1) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*Real.log (M:ℝ) →
      (Real.log (Real.log (Real.log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let U := cappedAdaptiveU M A
      ∀ (s : ℕ) (T : Finset ℕ) (z : ℕ → ℝ) (κ : ℝ) (E : Finset ℕ)
        (e : ℕ → ℕ × ℕ),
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
        e a ∈ B a ∧ 0 < h a ∧ X a < 1 ∧
        h a*cappedActualAtomValue (e a) ≤ M ∧
        cappedAdaptivePZero M A ≤ (M:ℝ)/↑(h a*cappedActualAtomValue (e a)) ∧
        a ∈ cappedActualExactBank 0 M (h a*cappedActualAtomValue (e a)) U ∧
        max (Y a-2) 0 ≤ max (X a+cappedActualAtomPrice z (e a)-1) 0+η) →
      let I := (window s M).filter (fun b => X b < 1)
      (∑ a ∈ T, max (Y a-2) 0) ≤
        ((1+ε)/(1-ε))*(∑ b ∈ I, Δ b)+η*(T.card:ℝ) := by
  classical
  filter_upwards [capped_actual_adaptive_forbidden_bank_relative ε ep,
    capped_actual_adaptive_V_budget 1 zero_lt_one,eventually_ge_atTop (2:ℕ)] with M rel vol hm
  intro A scale fine U s T z κ E e price h X S cutoff B Y Y₀ Δ rows I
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
    have ra := (rows a at').1
    obtain ⟨sg,rar,big⟩ := mem_filter.mp ra
    obtain ⟨rough,signif⟩ := mem_filter.mp sg
    obtain ⟨atom,wide⟩ := mem_filter.mp rough
    obtain ⟨pm,jp,_⟩ := (mem_cappedActualAtoms M a (e a)).mp atom
    have old := (rows a at').2.2.2.2.2.1
    have ap := (mem_Ioc.mp (mem_filter.mp old).1).1
    exact ⟨pm,wide,jp,signif,rar,big,(rows a at').2.1,fun p pp pd =>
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
    refine ⟨mem_filter.mpr ⟨bw,?_⟩,eq.1.symm,?_⟩
    · have hu : cappedActualLoad U z k.1 < 1 := by
        obtain ⟨a,at',rfl⟩ := mem_image.mp hk
        have ap := (mem_Ioc.mp (mem_filter.mp (rows a at').2.2.2.2.2.1).1).1
        exact (eqX a ap).symm ▸ (rows a at').2.2.1
      have eh : h b = k.1 := eq.1
      rwa [eqX b bp,eh]
    · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
        ⟨(mem_cappedActualAtoms M b k.2).mpr ⟨pm,jp,eq.2⟩,wide⟩,signif⟩,rar,?_⟩
      have eh : h b = k.1 := eq.1
      rwa [eh]
  have sourceCharge (a : ℕ) (ha : a ∈ T) :
      max (Y a-2) 0 ≤ W (key a)+η := by
    have ap := (mem_Ioc.mp (mem_filter.mp (rows a ha).2.2.2.2.2.1).1).1
    simpa only [W,key,← eqX a ap] using (rows a ha).2.2.2.2.2.2
  have cmp (k : ℕ × (ℕ × ℕ)) (hk : k ∈ J) :
      ((T.filter (fun a => key a = k)).card:ℝ) ≤ ((1+ε)/(1-ε))*
        ((bank s k).card:ℝ) := by
    obtain ⟨a,at',rfl⟩ := mem_image.mp hk
    let d := h a*v (e a)
    have dpos : 0 < d := Nat.mul_pos (rows a at').2.1
      (pow_pos (mem_filter.mp (bi (key a) hk).1).2.pos _)
    have dM : d ≤ M := (rows a at').2.2.2.1
    have len : cappedAdaptivePZero M A ≤ (M:ℝ)/d := (rows a at').2.2.2.2.1
    have target := rel A scale fine s d ∅ dpos dM len (by simp) (by simp; positivity)
    have zero := rel A scale fine 0 d ∅ dpos dM len (by simp) (by simp; positivity)
    simp at target zero
    have sub : T.filter (fun b => key b = key a) ⊆ bank 0 (key a) := by
      intro b bt
      obtain ⟨bt',eq⟩ := mem_filter.mp bt
      have be := (rows b bt').2.2.2.2.2.1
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
        _ ≤ Δ b := capped_actual_large_rare_resource M U b κ (cutoff (h b)) z E price (mem_filter.mp hb).2.le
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


end Erdos708
