import Erdos708.CappedActualRegularSecond
import Erdos708.CappedActualAssembly
import Erdos708.CappedActualLowRankAnchor
import Erdos708.CappedActualRootGeometry

namespace Erdos708
open Finset Real

/-- §9: no rare or small-rare expanded unsaturated source case.
q₂ carries the excess after the first two regular primes are identified. -/
theorem capped_unsaturated_regular_singleton_charge_real
    (R : Finset ℕ) (z : ℕ → ℝ) (e M : ℕ) (N s' σ : ℝ)
    (ep : 0 < e) (em : (e:ℝ)^3 ≤ N) (NM : N ≤ M) (sp : 0 ≤ σ) (su : s' < 1)
    (pos : ∀ p ∈ R, 0 < p) (price : ∀ p ∈ R, z p ≤ 1)
    (fit : (e:ℝ)*((R.prod id:ℕ):ℝ) ≤ N) (over : 2 < s'+R.sum z)
    (second : ∀ p ∈ R, ∀ q ∈ R, ∀ J : Finset ℕ,
      J ⊆ R → (∀ a ∈ J, a ≤ q) → p*J.prod id*q ≤ M →
      z p+J.sum z ≤ 1+σ) :
    let q₁ := R.sup id
    let q₂ := (R.erase q₁).sup id
    q₁ ∈ R ∧ q₂ ∈ R ∧ q₂ < q₁ ∧
      max (s'+R.sum z-2) 0 ≤ max (s'+z q₂-1) 0+σ ∧
      sqrt ((N:ℝ)/e) ≤ (N:ℝ)/(e*(q₂:ℝ)) ∧
      (N:ℝ)^(1/3:ℝ) ≤ (N:ℝ)/(e*(q₂:ℝ)) := by
  classical
  intro q₁ q₂
  have rn : R.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at over
    linarith only [over,su]
  have topMem (T : Finset ℕ) (tn : T.Nonempty) : T.sup id ∈ T := by
    obtain ⟨p,hp,eq⟩ := exists_mem_eq_sup T tn id
    simpa only [id_eq] using eq ▸ hp
  have q1 : q₁ ∈ R := topMem R rn
  have r2 : (R.erase q₁).Nonempty := by
    by_contra hn
    have h := add_sum_erase R z q1
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty,add_zero] at h
    linarith only [h,price q₁ q1,over,su]
  have q2e : q₂ ∈ R.erase q₁ := topMem (R.erase q₁) r2
  obtain ⟨ne,q2⟩ := mem_erase.mp q2e
  have qle : q₂ ≤ q₁ := le_sup (f := id) q2
  have qlt : q₂ < q₁ := lt_of_le_of_ne qle ne
  let J := (R.erase q₁).erase q₂
  have js : J ⊆ R := (erase_subset _ _).trans (erase_subset _ _)
  have jq : ∀ a ∈ J, a ≤ q₂ := fun a ha => le_sup (f := id) (mem_erase.mp ha).2
  have prod : R.prod id = q₁*J.prod id*q₂ := by
    rw [← mul_prod_erase R id q1,← mul_prod_erase (R.erase q₁) id q2e]
    simp only [id_eq,J]
    ring
  have loose : R.prod id ≤ M := by
    have h := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ e by exact_mod_cast ep)
      (Nat.cast_nonneg (α := ℝ) (R.prod id))
    rw [one_mul] at h
    exact_mod_cast h.trans (fit.trans NM)
  have hsecond := second q₁ q1 q₂ q2 J js jq (prod ▸ loose)
  have sums : R.sum z = z q₁+J.sum z+z q₂ := by
    rw [← add_sum_erase R z q1,← add_sum_erase (R.erase q₁) z q2e]
    dsimp [J]
    ring
  have pay : max (s'+R.sum z-2) 0 ≤ max (s'+z q₂-1) 0+σ := by
    refine max_le ?_ (by positivity)
    linarith only [sums,hsecond,le_max_left (s'+z q₂-1) (0:ℝ)]
  have qsq : q₂^2 ≤ q₁*J.prod id*q₂ := by
    have j1 : 1 ≤ J.prod id := prod_pos fun p hp => pos p (js hp)
    calc
      q₂^2 ≤ q₁*q₂ := by rw [pow_two]; exact Nat.mul_le_mul_right _ qle
      _ ≤ _ := Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul_left q₁ j1)
  have ec : (0:ℝ) < e := Nat.cast_pos.mpr ep
  have qc : (0:ℝ) < q₂ := Nat.cast_pos.mpr (pos q₂ q2)
  have Nc : (0:ℝ) < N := (pow_pos ec _).trans_le em
  have qle' : (q₂:ℝ) ≤ sqrt ((N:ℝ)/e) := by
    apply le_sqrt_of_sq_le
    apply (le_div_iff₀ ec).mpr
    have qq : (q₂:ℝ)^2 ≤ ((R.prod id:ℕ):ℝ) := by
      rw [← prod] at qsq
      exact_mod_cast qsq
    exact (mul_le_mul_of_nonneg_right qq ec.le).trans (by simpa [mul_comm] using fit)
  have hS : sqrt ((N:ℝ)/e) ≤ (N:ℝ)/(e*(q₂:ℝ)) := by
    apply (le_div_iff₀ (mul_pos ec qc)).mpr
    have z := mul_le_mul_of_nonneg_left qle' (show 0 ≤ sqrt ((N:ℝ)/e)*(e:ℝ) by positivity)
    have eq : sqrt ((N:ℝ)/e)*e*sqrt ((N:ℝ)/e) = N := by
      rw [mul_comm (sqrt ((N:ℝ)/e)) (e:ℝ),mul_assoc,mul_self_sqrt (by positivity)]
      field_simp [ec.ne']
    rw [eq] at z
    simpa [mul_assoc] using z
  have eN : (e:ℝ) ≤ (N:ℝ)^(1/3:ℝ) := by
    have ee : (e:ℝ)^3 ≤ N := em
    have zz := rpow_le_rpow (pow_nonneg ec.le 3) ee (by norm_num : (0:ℝ)≤1/3)
    rwa [← rpow_natCast,← rpow_mul ec.le,show ((3:ℕ):ℝ)*(1/3)=1 by norm_num,rpow_one] at zz
  have cubic : (N:ℝ)^(1/3:ℝ) ≤ sqrt ((N:ℝ)/e) := by
    apply le_sqrt_of_sq_le
    apply (le_div_iff₀ ec).mpr
    calc
      _ ≤ ((N:ℝ)^(1/3:ℝ))^2*(N:ℝ)^(1/3:ℝ) :=
        mul_le_mul_of_nonneg_left eN (by positivity)
      _ = _ := by
        rw [← rpow_natCast,← rpow_mul Nc.le,← rpow_add Nc,
          show (1/3:ℝ)*((2:ℕ):ℝ)+1/3 = 1 by norm_num,rpow_one]
  exact ⟨q1,q2,qlt,pay,hS,cubic.trans hS⟩

noncomputable def cappedRareLabelValue (e : Option (ℕ×ℕ)) : ℕ :=
  e.elim 1 cappedActualAtomValue

set_option maxHeartbeats 450000 in
/-- §9: instantiate the expanded-unsaturated singleton charge on an
actual surviving canonical source row and recover its exact label bank. -/
theorem capped_actual_unsaturated_singleton_source
    (M U b : ℕ) (κ τ : ℝ) (z : ℕ → ℝ) (E G : Finset ℕ)
    (hb : b ∈ window 0 M) (tp : 0 ≤ τ)
    (price : ∀ p ∈ primesTo M, z p ≤ 1) :
    let h := slowActualProfile U b
    let N := (M:ℝ)/h
    let T := N^(1/3:ℝ)
    let S := cappedActualSignificantAtoms M U b κ z
    let R := (S.filter (fun a => a.1 ∉ E ∧ a.2 = 1)).image Prod.fst
    let opt := cappedAssemblyFirstRare M U b κ T z E
    let e := cappedRareLabelValue opt
    let s' := cappedActualLoad M z h+cappedAssemblyRarePrice z opt
    let Y := cappedActualLoad M z h+S.sum (cappedActualAtomPrice z)
    ((S.filter (fun a => a.1 ∈ E ∨ a.2 ≠ 1)).card ≤ 1) →
    cappedAssemblyLargeRareAtoms M U b κ T z E = ∅ →
    R ⊆ G →
    s' < 1 → 2 < Y →
    (∀ p ∈ G, ∀ q ∈ G, ∀ J : Finset ℕ,
      J ⊆ G → (∀ a ∈ J, a ≤ q) → p*J.prod id*q ≤ M →
      z p+J.sum z ≤ 1+τ) →
    ∃ q ∈ R,
      b.factorization q = 1 ∧ ¬q ∣ h*e ∧ b ∈ cappedActualExactBank 0 M (h*e*q) U ∧
      T ≤ (M:ℝ)/((h*e*q:ℕ):ℝ) ∧
      max (Y-2) 0 ≤ max (s'+z q-1) 0+τ := by
  classical
  intro h N T S R opt e s' Y one noLarge rG unsat over second
  let V := cappedActualExternalAtoms M U b
  let w := cappedActualAtomPrice z
  let v := cappedActualAtomValue
  let Q := S.filter (fun a => a.1 ∉ E ∧ a.2=1)
  let L : Finset (ℕ×ℕ) := opt.elim ∅ (fun a => {a})
  have bp := (mem_Ioc.mp hb).1
  obtain ⟨hp,divs,sm,clean⟩ := slowActualProfile_spec U b bp
  have bM : b ≤ M := by simpa using (mem_Ioc.mp hb).2
  have hM : h≤M := (Nat.le_of_dvd bp divs).trans bM
  have hr : (0:ℝ) < h := Nat.cast_pos.mpr hp
  have N1 : 1 ≤ N := (le_div_iff₀ hr).mpr (by rw [one_mul]; exact_mod_cast hM)
  have N0 : 0 < N := zero_lt_one.trans_le N1
  have TN : T^3 = N := by
    dsimp [T]
    rw [← Real.rpow_natCast,← Real.rpow_mul N0.le,show (1/3:ℝ)*((3:ℕ):ℝ)=1 by norm_num,
      Real.rpow_one]
  have ST : S ⊆ V := filter_subset _ _
  have QT : Q ⊆ V := (filter_subset _ _).trans ST
  have fact (u : ℕ×ℕ) (hu : u∈V) := (mem_cappedActualAtoms M b u).mp (mem_filter.mp hu).1
  have vp (u : ℕ×ℕ) (hu : u∈V) : 0 < v u :=
    pow_pos (mem_filter.mp (fact u hu).1).2.pos _
  have optSpec : (match opt with
    | none => cappedAssemblySmallRareAtoms M U b κ T z E = ∅
    | some a => a ∈ cappedAssemblySmallRareAtoms M U b κ T z E ∧
       ∀ f ∈ cappedAssemblySmallRareAtoms M U b κ T z E, v a ≤ v f) :=
    capped_actual_first_rare_spec M U b κ T z E
  have Ldata : L ⊆ V ∧ Disjoint L Q ∧ L.prod v=e ∧ 0<e ∧ (e:ℝ)^3≤N := by
    cases he : opt with
    | none =>
      have ee : e=1 := by simp [e,cappedRareLabelValue,he]
      simpa [L,he,ee] using N1
    | some a =>
      have ha : a ∈ cappedAssemblySmallRareAtoms M U b κ T z E := by
        rw [he] at optSpec
        exact optSpec.1
      obtain ⟨asig,arare,asmall⟩ := mem_filter.mp ha
      have av := ST asig
      have ee : e=v a := by simp [e,cappedRareLabelValue,he,v]
      have ab : a ∉ Q := fun aQ => by
        obtain ⟨_,h1,h2⟩ := mem_filter.mp aQ
        exact arare.elim h1 (fun hn => hn h2)
      have cb : (e:ℝ)^3 ≤ N := by
        rw [ee,← TN]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) asmall 3
      exact ⟨by simpa [L,he] using av,by simpa [L,he] using ab,by simp [L,he,ee],
        ee.symm ▸ vp a av,cb⟩
  obtain ⟨LV,LQ,Lprod,e0,e3⟩ := Ldata
  have inj : Set.InjOn Prod.fst (↑Q : Set (ℕ×ℕ)) := by
    intro x hx y hy xy
    exact Prod.ext xy ((fact x (QT hx)).2.2.symm.trans
      ((congrArg (fun p => b.factorization p) xy).trans (fact y (QT hy)).2.2))
  have Rprod : R.prod id = Q.prod v := by
    change (Q.image Prod.fst).prod id = _
    rw [prod_image (fun _ hx _ hy he => inj hx hy he)]
    exact prod_congr rfl fun p ph => by
      change p.1 = p.1^p.2
      rw [(mem_filter.mp ph).2.2,pow_one]
  have Rsum : R.sum z = Q.sum w := by
    change (Q.image Prod.fst).sum z = _
    rw [sum_image (fun _ hx _ hy he => inj hx hy he)]
    refine sum_congr rfl fun p ph => ?_
    have h1 := (mem_filter.mp ph).2.2
    have pr := price p.1 (fact p (QT ph)).1
    simp [w,cappedActualAtomPrice,h1,min_eq_left pr]
  have data (p : ℕ) (pr : p∈R) : (p,1)∈Q ∧ p.Prime ∧ b.factorization p=1 := by
    obtain ⟨u,uq,eq⟩ := mem_image.mp pr
    have h1 := (mem_filter.mp uq).2.2
    have same : u=(p,1) := Prod.ext eq h1
    subst u
    exact ⟨uq,(mem_filter.mp (fact (p,1) (QT uq)).1).2,(fact (p,1) (QT uq)).2.2⟩
  have load : Y = s'+R.sum z := by
    have hload := capped_actual_source_small_rare_load M U b κ T z E one noLarge
    change S.sum w = cappedAssemblyRarePrice z opt+Q.sum w at hload
    dsimp only [Y,s']
    rw [Rsum,hload]
    ring
  have fit : (e:ℝ)*((R.prod id:ℕ):ℝ)≤N := by
    have hh : e*R.prod id ≤ M/h := by
      rw [Rprod,← Lprod,← prod_union LQ]
      calc
        _ ≤ V.prod v := prod_le_prod_of_subset_of_one_le' (union_subset LV QT)
          (fun u hu _ => vp u hu)
        _ = b/h := capped_actual_external_atom_product M U b hb
        _ ≤ _ := Nat.div_le_div_right bM
    have hh' : (e:ℝ)*((R.prod id:ℕ):ℝ) ≤ ((M/h:ℕ):ℝ) := by exact_mod_cast hh
    have fl : ((M/h:ℕ):ℝ) ≤ N := (le_div_iff₀ hr).mpr (by exact_mod_cast Nat.div_mul_le_self M h)
    exact hh'.trans fl
  have NM : N ≤ M := by
    exact div_le_self (Nat.cast_nonneg M) (by exact_mod_cast hp)
  have charge := capped_unsaturated_regular_singleton_charge_real R z e M N s' τ e0 e3 NM tp unsat
    (fun p hp => (data p hp).2.1.pos) (fun p hp => price p (fact (p,1) (QT (data p hp).1)).1)
    fit (by rwa [← load]) (fun p pp q qq J jR jq fits =>
      second p (rG pp) q (rG qq) J (jR.trans rG) jq fits)
  let q := (R.erase (R.sup id)).sup id
  obtain ⟨_,qr,_,pay,_,quo⟩ := charge
  have qdata := data q qr
  have qL : (q,1) ∉ L := fun hmem => disjoint_left.mp LQ hmem qdata.1
  have qext : U < q := (mem_filter.mp (QT qdata.1)).2
  have qhe : ¬q ∣ h*e := by
    intro dv
    rcases qdata.2.1.dvd_mul.mp dv with qh | qe
    · have hsmall := sm q qdata.2.1 qh
      have hh := mem_range.mp (mem_filter.mp hsmall).1
      omega
    · cases he : opt with
      | none =>
        have ee : e=1 := by simp [e,cappedRareLabelValue,he]
        rw [ee] at qe
        exact qdata.2.1.ne_one (Nat.dvd_one.mp qe)
      | some x =>
        have xl : x∈L := by simp [L,he]
        have xv := fact x (LV xl)
        have ee : e=x.1^x.2 := by simp [e,cappedRareLabelValue,he,cappedActualAtomValue]
        rw [ee] at qe
        have qq := (Nat.prime_dvd_prime_iff_eq qdata.2.1 (mem_filter.mp xv.1).2).mp
          (qdata.2.1.dvd_of_dvd_pow qe)
        have same : x=(q,1) := Prod.ext qq.symm
          (xv.2.2.symm.trans ((congrArg (fun p => b.factorization p) qq.symm).trans qdata.2.2))
        exact qL (same ▸ xl)
  let B := insert (q,1) L
  have BV : B ⊆ V := insert_subset (QT qdata.1) LV
  have bprod : B.prod v = e*q := by
    dsimp [B]
    rw [prod_insert qL,Lprod]
    simp [v,cappedActualAtomValue,mul_comm]
  have bank : b∈cappedActualExactBank 0 M h U := by
    have src := capped_saturated_smooth_bank 0 M U b hb
    simpa only [← capped_actual_profile_eq_smooth U b bp] using src
  have bank' := capped_actual_exact_bank_extend_omitted 0 M h U b B hp bank
    (fun p pp => (mem_filter.mp (BV pp)).1) (by
      intro p pp
      have ext := (mem_filter.mp (BV pp)).2
      refine ⟨ext,?_⟩
      intro dh
      have pp' := (mem_filter.mp (fact p (BV pp)).1).2
      have pm := mem_range.mp (mem_filter.mp (sm p.1 pp' dh)).1
      omega)
  rw [bprod,← Nat.mul_assoc] at bank'
  refine ⟨q,qr,qdata.2.2,qhe,bank',?_,?_⟩
  · change T ≤ _
    change T ≤ N/((e:ℝ)*(q:ℝ)) at quo
    simpa only [N,Nat.cast_mul,div_div,mul_assoc] using quo
  · rwa [load]

end Erdos708
