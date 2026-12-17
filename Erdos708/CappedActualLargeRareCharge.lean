import Erdos708.CappedActualOmittedTail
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

/-- The actual large-rare row satisfies its exact bank charge. -/
theorem capped_actual_large_rare_row_actual
    (M U a : ℕ) (κ η σ P₀ : ℝ) (z : ℕ → ℝ) (E : Finset ℕ) (e : ℕ × ℕ)
    (src : a ∈ window 0 M) (up : 0 < U)
    (su : 0 ≤ σ) (en : 0 ≤ η)
    (price : ∀ p ∈ primesTo M, z p ≤ 1) :
    let h := slowActualProfile U a
    let B := cappedActualExternalAtoms M U a
    let S := cappedActualSignificantAtoms M U a κ z
    let v := cappedActualAtomValue
    let w := cappedActualAtomPrice z
    let c := (cappedActualSmallAtoms M U a).sum w
    let R := S.filter (fun u => u.1 ∈ E ∨ u.2 ≠ 1)
    let cutoff := Real.exp (Real.log ((M:ℝ)/h)/3)
    c < 1 → 2+σ < c+S.sum w →
    e ∈ cappedAssemblyLargeRareAtoms M U a κ cutoff z E →
    R.card ≤ 1 → U^4200 ≤ (B\S).prod v →
    P₀ ≤ Real.sqrt ((M:ℝ)/h) →
    (∀ D ⊆ S, ∀ q ∈ D, (∀ b ∈ D, b.1 ∉ E ∧ b.2 = 1) →
      1+σ ≤ c+D.sum w → M*v q < h*U^4200*(D.prod v)^2) →
    (∀ p r : ℕ, ∀ L : List ℕ,
      p∈primesTo M → U<p → κ<z p → p∉E →
      (∀ q ∈ L, q∈primesTo M ∧ U<q ∧ κ<z q ∧ q∉E ∧ q≤r) →
      p*L.prod*r≤M → z p+(L.map z).sum≤1+η) →
    0<h ∧ h*v e≤M ∧ P₀≤(M:ℝ)/↑(h*v e) ∧
    a ∈ cappedActualExactBank 0 M (h*v e) U ∧
    max (c+S.sum w-2) 0 ≤ max (c+w e-1) 0+η := by
  classical
  intro h B S v w c R cutoff cu over er unique slack pz excluded second
  let D := S.filter (fun u => u.1 ∉ E ∧ u.2 = 1)
  let G := D.image Prod.fst
  have ap := (mem_Ioc.mp src).1
  have prof := slowActualProfile_spec U a ap
  have hpos : 0 < h := prof.1
  have sa : S ⊆ B := filter_subset _ _
  have ba : B ⊆ cappedActualAtoms M a := filter_subset _ _
  have ds : D ⊆ S := filter_subset _ _
  have eaS := (mem_filter.mp er).1
  have eR : e ∈ R := mem_filter.mpr ⟨eaS,(mem_filter.mp er).2.1⟩
  have aspec (u : ℕ × ℕ) (hu : u ∈ S) := (mem_cappedActualAtoms M a u).mp (ba (sa hu))
  have ep : 0 < v e := pow_pos (mem_filter.mp (aspec e eaS).1).2.pos _
  have eqR : R = {e} := by
    ext x
    exact ⟨fun hx => mem_singleton.mpr (card_le_one.mp unique x hx e eR),
      fun hx => (mem_singleton.mp hx).symm ▸ eR⟩
  have load : S.sum w = w e+D.sum w := by
    have split : R.sum w+D.sum w = S.sum w := by
      simpa only [R,D,not_or,not_not] using
        sum_filter_add_sum_filter_not S (fun u => u.1 ∈ E ∨ u.2 ≠ 1) w
    rw [eqR,sum_singleton] at split
    exact split.symm
  have first (u : ℕ × ℕ) (hu : u ∈ D) := (mem_filter.mp hu).2.2
  have dv (u : ℕ × ℕ) (hu : u ∈ D) : v u = u.1 := by simp [v,cappedActualAtomValue,first u hu]
  have dw (u : ℕ × ℕ) (hu : u ∈ D) : w u = z u.1 := by
    simpa [w,cappedActualAtomPrice,first u hu] using min_eq_left (price _ (aspec u (ds hu)).1)
  have ginj : Set.InjOn Prod.fst (↑D : Set (ℕ × ℕ)) := fun u hu f hf eq =>
    Prod.ext eq ((first u hu).trans (first f hf).symm)
  have dprod : G.prod id = D.prod v := by
    rw [prod_image ginj]
    exact prod_congr rfl fun u hu => (dv u hu).symm
  have dsum : G.sum z = D.sum w := by
    rw [sum_image ginj]
    exact sum_congr rfl fun u hu => (dw u hu).symm
  have Sprod : S.prod v = v e*D.prod v := by
    have dis : Disjoint R D := disjoint_left.mpr (by
      intro u ur ud
      obtain ⟨noE,one⟩ := (mem_filter.mp ud).2
      exact ((mem_filter.mp ur).2).elim noE (fun h => h one))
    have cover : R∪D = S := by
      ext u
      simp only [R,D,mem_union,mem_filter]
      by_cases her : u.1 ∈ E <;> by_cases he2 : u.2 = 1 <;> simp [her,he2]
    rw [← cover,prod_union dis,eqR,prod_singleton]
  have allSpl : B.prod v = S.prod v*(B\S).prod v := by
    rw [mul_comm,prod_sdiff sa]
  have hBank : a ∈ cappedActualExactBank 0 M h U := by
    refine mem_filter.mpr ⟨src,prof.2.1,?_,prof.2.2.2⟩
    change h.Coprime (a/h)
    by_contra hn
    obtain ⟨p,pp,ph,pq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact prof.2.2.2 p (prof.2.2.1 p pp ph) pq
  have out (u : ℕ × ℕ) (hu : u ∈ B) : U < u.1 ∧ ¬u.1 ∣ h := by
    have gt := (mem_filter.mp hu).2
    have pp := (mem_filter.mp ((mem_cappedActualAtoms M a u).mp (ba hu)).1).2
    exact ⟨gt,fun pd => (not_le_of_gt gt)
      (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (prof.2.2.1 _ pp pd)).1))⟩
  have allBank := capped_actual_exact_bank_extend_omitted 0 M h U a B hpos hBank ba out
  have allPos : 0 < h*B.prod v := Nat.mul_pos hpos (prod_pos (fun u hu => pow_pos
      (mem_filter.mp ((mem_cappedActualAtoms M a u).mp (ba hu)).1).2.pos _))
  have allDiv := (capped_actual_exact_bank_mem_factorization 0 M _ U a allPos).mp allBank |>.2.1
  have capTotal : h*U^4200*(v e*G.prod id) ≤ M := by
    have hh := (Nat.mul_le_mul_right (h*(v e*G.prod id)) slack)
    have hM : h*B.prod v ≤ M := (Nat.le_of_dvd ap allDiv).trans
      (by simpa only [zero_add] using (mem_Ioc.mp src).2)
    rw [allSpl,Sprod,← dprod] at hM
    calc
      _ = U^4200*(h*(v e*G.prod id)) := by ac_rfl
      _ ≤ (B\S).prod v*(h*(v e*G.prod id)) := hh
      _ = h*((v e*G.prod id)*(B\S).prod v) := by ac_rfl
      _ ≤ M := hM
  have cap : h*v e*G.prod id ≤ M := by
    calc
      _ = 1*(h*(v e*G.prod id)) := by rw [one_mul,mul_assoc]
      _ ≤ U^4200*(h*(v e*G.prod id)) := Nat.mul_le_mul_right _ (Nat.pow_pos up)
      _ = h*U^4200*(v e*G.prod id) := by ac_rfl
      _ ≤ M := capTotal
  have hcub : M < h*(v e)^3 := by
    have mr : (0:ℝ) < M := Nat.cast_pos.mpr (ap.trans_le
      (by simpa only [zero_add] using (mem_Ioc.mp src).2))
    have hpr : (0:ℝ) < h := Nat.cast_pos.mpr hpos
    have large : cutoff < (v e:ℝ) := (mem_filter.mp er).2.2
    have pow3 : cutoff^3 < (v e:ℝ)^3 := pow_lt_pow_left₀ large (Real.exp_pos _).le (by decide)
    have eq : cutoff^3 = (M:ℝ)/h := by
      unfold cutoff
      rw [← Real.exp_nat_mul _ 3, Nat.cast_ofNat,show (3:ℝ)*(Real.log ((M:ℝ)/h)/3) = Real.log ((M:ℝ)/h) by ring,
        Real.exp_log (div_pos mr hpr)]
    rw [eq] at pow3
    have := (div_lt_iff₀ hpr).mp pow3
    exact_mod_cast (by simpa only [mul_comm] using this : (M:ℝ) < (h:ℝ)*(v e:ℝ)^3)
  have wc : w e ≤ 1 := min_le_right _ _
  have hdLoad : 1+σ ≤ c+D.sum w := by linarith only [over,load,wc]
  have Ginfo (p : ℕ) (hp : p ∈ G) :
      p ∈ primesTo M ∧ U<p ∧ κ<z p ∧ p∉E := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    exact ⟨(aspec u (ds hu)).1,(mem_filter.mp (sa (ds hu))).2,
      (dw u hu) ▸ (mem_filter.mp (ds hu)).2,(mem_filter.mp hu).2.1⟩
  have exc (p : ℕ) (hp : p ∈ G) (_max : ∀ q ∈ G, q ≤ p) : v e < (G.erase p).prod id := by
    apply lt_of_not_ge
    intro hne
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    have eqd₀ : q.1*(G.erase q.1).prod id = G.prod id := by
      simpa only [id,insert_erase hp] using (prod_insert (f := id) (not_mem_erase q.1 G)).symm
    have le : G.prod id ≤ v e*q.1 := by
      rw [← eqd₀,mul_comm (v e)]
      exact Nat.mul_le_mul_left _ hne
    have cut := excluded D ds q hq (fun b hb => (mem_filter.mp hb).2) hdLoad
    rw [← dprod,dv q hq] at cut
    have le' : h*U^4200*(G.prod id)^2 ≤ M*q.1 := by
      calc
        _ ≤ (h*U^4200*(v e*G.prod id))*q.1 := by
          rw [pow_two]
          calc
            _ = (h*U^4200*G.prod id)*G.prod id := by ac_rfl
            _ ≤ (h*U^4200*G.prod id)*(v e*q.1) := Nat.mul_le_mul_left _ le
            _ = _ := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right _ capTotal
    exact (not_le_of_gt cut) le'
  have row := capped_actual_large_rare_row_bound M h (v e) G z c (w e) η hpos cu wc en
    (by rw [dsum, add_assoc,← load]; linarith only [over,su])
    (fun p hp => (mem_filter.mp (Ginfo p hp).1).2.pos) cap hcub exc
    (fun p hp r L data bound =>
      second p r L (Ginfo p hp).1 (Ginfo p hp).2.1 (Ginfo p hp).2.2.1 (Ginfo p hp).2.2.2
        (fun q hq => ⟨(Ginfo q (data q hq).1).1,(Ginfo q (data q hq).1).2.1,
          (Ginfo q (data q hq).1).2.2.1,(Ginfo q (data q hq).1).2.2.2,(data q hq).2⟩) bound)
  have le : h*v e ≤ M := by
    exact (Nat.mul_le_mul_left _ (by simpa only [pow_one] using Nat.pow_le_pow_right ep (by decide : 1 ≤ 2))).trans row.1
  have pz' : P₀ ≤ (M:ℝ)/↑(h*v e) := by
    have hp : (0:ℝ) < h := Nat.cast_pos.mpr hpos
    have er : (0:ℝ) < v e := Nat.cast_pos.mpr ep
    have NN : (0:ℝ) ≤ (M:ℝ)/h := by positivity
    have bound : (v e:ℝ)^2 ≤ (M:ℝ)/h := (le_div_iff₀ hp).mpr
      (by exact_mod_cast (by simpa only [mul_comm] using row.1 : (v e)^2*h ≤ M))
    have up' : (v e:ℝ) ≤ Real.sqrt ((M:ℝ)/h) := (Real.le_sqrt (by positivity) NN).mpr bound
    have sb := mul_le_mul_of_nonneg_left up' (Real.sqrt_nonneg ((M:ℝ)/h))
    rw [← pow_two,Real.sq_sqrt NN] at sb
    rw [Nat.cast_mul,div_mul_eq_div_div]
    exact pz.trans ((le_div_iff₀ er).mpr (by simpa only [mul_comm] using sb))
  have one : a ∈ cappedActualExactBank 0 M (h*v e) U := by
    have vv := capped_actual_exact_bank_extend_omitted 0 M h U a {e} hpos hBank
      (by intro u hu; rw [mem_singleton.mp hu]; exact ba (sa eaS))
      (by intro u hu; rw [mem_singleton.mp hu]; exact out e (sa eaS))
    simpa only [prod_singleton] using vv
  exact ⟨hpos,le,pz',one,by simpa only [load,dsum,add_assoc] using row.2⟩


end Erdos708
