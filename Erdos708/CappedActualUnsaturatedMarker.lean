import Erdos708.CappedActualMarkerLabels
import Erdos708.CappedActualUnsaturatedPayment
import Erdos708.CappedActualRootCredit
import Erdos708.CappedActualUnsaturatedSource

namespace Erdos708
open Finset Filter Real

/-- Fixed small-rare profile: compose exact source/target bank comparison
with the actual unsaturated target hinge accounting. -/
theorem capped_actual_fixed_unsaturated_payment
    (A T G : Finset ℕ) (s M h e U : ℕ) (label : ℕ → ℕ)
    (z Y : ℕ → ℝ) (s' τ ε : ℝ)
    (hp : 0 < h) (ep : 0 < e) (su : s' ≤ 1) (en : 0 ≤ ε) (e1 : ε < 1)
    (regular : ∀ q ∈ G, q.Prime ∧ ¬q ∣ h*e ∧ 0 ≤ z q)
    (sub : ∀ a ∈ A, label a ∈ G)
    (pay : ∀ a ∈ A, max (Y a-2) 0 ≤ max (s'+z (label a)-1) 0+τ)
    (cap : ∀ q ∈ G, (1-ε)*(((A.filter (fun a => label a=q)).card):ℝ) ≤
      (1+ε)*((cappedActualExactBank s M (h*e*q) U ∩ T).card:ℝ)) :
    let R := fun b : ℕ => G.filter (fun q => b.factorization q=1)
    (∑ a ∈ A, max (Y a-2) 0) ≤
      ((1+ε)/(1-ε))*(∑ b ∈ T, max (s'+(R b).sum z-1) 0)+τ*(A.card:ℝ) := by
  intro R
  let η := 2*ε/(1-ε)
  have ep' : 0 < 1-ε := by linarith
  have en' : 0 ≤ η := div_nonneg (by positivity) ep'.le
  have eq : 1+η = (1+ε)/(1-ε) := by
    apply (eq_div_iff ep'.ne').mpr
    dsimp [η]
    field_simp [ep'.ne']; ring
  have p := capped_unsaturated_singleton_profile_payment A T G s M h e U label z Y s' τ η
    hp ep su en' regular sub pay (by
      intro q hq
      rw [eq,div_mul_eq_mul_div]
      exact (le_div_iff₀ ep').mpr (by simpa only [mul_comm] using cap q hq))
  simpa only [eq] using p

/-- Full prime-power marker cutoff only sees the integer floor of the real threshold. -/
theorem capped_first_rare_floor_cutoff (M U b : ℕ) (κ T : ℝ) (z : ℕ→ℝ)
    (E : Finset ℕ) (tn : 0 ≤ T) :
    cappedAssemblyFirstRare M U b κ T z E =
      cappedAssemblyFirstRare M U b κ (⌊T⌋₊:ℕ) z E := by
  classical
  have eq : cappedAssemblySmallRareAtoms M U b κ T z E =
      cappedAssemblySmallRareAtoms M U b κ (⌊T⌋₊:ℕ) z E := by
    ext a
    simp only [cappedAssemblySmallRareAtoms,mem_filter]
    constructor
    · rintro ⟨ha,ar,hc⟩
      exact ⟨ha,ar,by exact_mod_cast Nat.le_floor hc⟩
    · rintro ⟨ha,ar,hc⟩
      exact ⟨ha,ar,hc.trans (Nat.floor_le tn)⟩
  let pick (S : Finset (ℕ×ℕ)) : Option (ℕ×ℕ) :=
    if ne : S.Nonempty then some ((exists_min_image S cappedActualAtomValue ne).choose) else none
  exact congrArg pick eq

set_option maxHeartbeats 650000 in
theorem capped_eventual_fixed_unsaturated_marker_payment
    (ε : ℝ) (ep : 0 < ε) (e1 : ε < 1) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      ∀ (s h : ℕ) (E G S : Finset ℕ) (opt : Option (ℕ×ℕ))
        (κ τ : ℝ) (z Y : ℕ→ℝ) (label : ℕ→ℕ),
      let U := cappedAdaptiveU M A
      let C := exp (1+log 4/log 2-log (log 2)+2/log 2)
      let T := ((M:ℝ)/h)^(1/3:ℝ)
      let e := opt.elim 1 cappedActualAtomValue
      let s' := cappedActualLoad U z h+cappedAssemblyRarePrice z opt
      let B := (window s M).filter (fun b =>
        slowActualProfile U b=h ∧ cappedAssemblyFirstRare M U b κ T z E=opt)
      let R := fun b : ℕ => G.filter (fun q => b.factorization q=1)
      0<h → 0<U → s'≤1 →
      (∀ p : ℕ, p.Prime → p∣h → p≤U) →
      (∀ p ∈ E, p ∈ primesTo M ∧ U<p) →
      ((∑ p ∈ E, 1/(p:ℝ))+1/(U:ℝ) ≤ ε/(144*C)) →
      (∀ q ∈ G, q ∈ primesTo M ∧ U<q ∧ q∉E ∧ ¬q∣h*e ∧ 0≤z q) →
      (match (generalizing := false) opt with
        | none => True
        | some a => a.1∈primesTo M ∧ U<a.1 ∧ 0<a.2 ∧
          κ<cappedActualAtomPrice z a ∧ (a.1∈E ∨ a.2≠1) ∧ (cappedActualAtomValue a:ℝ)≤T) →
      T ≥ cappedAdaptivePZero M A →
      (∀ a ∈ S, label a ∈ G ∧ a ∈ cappedActualExactBank 0 M (h*e*label a) U ∧
        T≤(M:ℝ)/↑(h*e*label a) ∧
        max (Y a-2) 0≤max (s'+z (label a)-1) 0+τ) →
      (∑ a ∈ S, max (Y a-2) 0)≤
        ((1+ε)/(1-ε))*(∑ b ∈ B, max (s'+(R b).sum z-1) 0)+τ*(S.card:ℝ) := by
  classical
  filter_upwards [capped_actual_marker_label_compare ε ep e1.le] with M compare
  intro A range lower s h E G S opt κ τ z Y label U C T e s' B R hp Up su smooth eData mass
    regular optData scale src
  have t0 : 0 ≤ T := Real.rpow_nonneg (by positivity) _
  have ep' : 0 < e := by
    cases he : opt with
    | none => simp [e,he]
    | some a =>
      rw [he] at optData
      have ap := (mem_filter.mp optData.1).2.pos
      simpa [e,he,cappedActualAtomValue] using pow_pos ap a.2
  refine capped_actual_fixed_unsaturated_payment S B G s M h e U label z Y s' τ ε
    hp ep' su ep.le e1 (fun q hq => ⟨(mem_filter.mp (regular q hq).1).2,(regular q hq).2.2.2⟩)
    (fun a ha => (src a ha).1) (fun a ha => (src a ha).2.2.2) ?_
  intro q hq
  let S' := S.filter (fun a => label a=q)
  by_cases ne : S'.Nonempty
  · obtain ⟨a,ha⟩ := ne
    obtain ⟨aS,ae⟩ := mem_filter.mp ha
    let D : Finset (ℕ×ℕ) := insert (q,1) (opt.elim ∅ (fun a => {a}))
    let k := h*e*q
    have Hfloor : T ≤ (M:ℝ)/k := by simpa only [k,ae] using (src a aS).2.2.1
    have kM : k≤M := by
      have bw := (mem_filter.mp (src a aS).2.1).1
      have dv := (mem_filter.mp (src a aS).2.1).2.1
      rw [ae] at dv
      exact (Nat.le_of_dvd (mem_Ioc.mp bw).1 dv).trans (by simpa using (mem_Ioc.mp bw).2)
    have src' : S' ⊆ cappedActualExactBank 0 M k U := by
      intro b hb
      obtain ⟨bs,be⟩ := mem_filter.mp hb
      simpa only [k,be] using (src b bs).2.1
    have qData := regular q hq
    have split :
        D.prod cappedActualAtomValue=e*q ∧
        (∀ x∈D, x.1∈primesTo M ∧ U<x.1 ∧ 0<x.2) ∧
        Set.InjOn Prod.fst (↑D : Set (ℕ×ℕ)) ∧
        (match (generalizing := false) opt with
          | none => D.image Prod.fst = {q} ∧ (⌊T⌋₊:ℝ)≤(M:ℝ)/k
          | some f => D.image Prod.fst = insert f.1 {q} ∧ f∈D ∧
            κ<cappedActualAtomPrice z f ∧ (f.1∈E ∨ f.2≠1) ∧
            cappedActualAtomValue f≤⌊T⌋₊ ∧ (cappedActualAtomValue f:ℝ)≤(M:ℝ)/k) := by
      cases he : opt with
      | none =>
        have de : D={(q,1)} := by simp [D,he]
        have ee : e=1 := by simp [e,he]
        rw [de,ee]
        simp only [sum_singleton,prod_singleton,cappedActualAtomValue,pow_one,one_mul,
          mem_singleton,forall_eq,Set.injOn_singleton,image_singleton,true_and]
        refine ⟨⟨qData.1,qData.2.1,by decide⟩,?_,(Nat.floor_le t0).trans Hfloor⟩
        intro x hx y hy _
        have xx : x=(q,1) := by simpa using hx
        have yy : y=(q,1) := by simpa using hy
        exact xx.trans yy.symm
      | some x =>
        rw [he] at optData
        obtain ⟨xm,xu,xp,xprice,xrare,xT⟩ := optData
        have de : D=insert (q,1) {x} := by simp [D,he]
        have ee : e=cappedActualAtomValue x := by simp [e,he]
        have nq : q≠x.1 := by
          intro eq
          apply qData.2.2.2.1
          rw [ee,eq]
          exact dvd_mul_of_dvd_right (dvd_pow_self _ xp.ne') _
        have n : (q,1)∉({x}:Finset (ℕ×ℕ)) := fun m => nq (congrArg Prod.fst (mem_singleton.mp m))
        refine ⟨?_,?_,?_,?_⟩
        · rw [de,ee,prod_insert n,prod_singleton]
          simp [cappedActualAtomValue,mul_comm]
        · intro y hy
          rw [de] at hy
          rcases mem_insert.mp hy with rfl|hy
          · exact ⟨qData.1,qData.2.1,by change 0<(1:ℕ); decide⟩
          · rw [mem_singleton.mp hy]
            exact ⟨xm,xu,xp⟩
        · rw [de]
          intro x' hx y' hy eq
          simp only [coe_insert,coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
          rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
          · rfl
          · exact (nq eq).elim
          · exact (nq eq.symm).elim
          · rfl
        · refine ⟨?_,by rw [de]; simp,xprice,xrare,Nat.le_floor xT,xT.trans Hfloor⟩
          rw [de,image_insert,image_singleton]
          ext p
          simp [or_comm]
    obtain ⟨prodD,prD,di,op⟩ := split
    have kk : h*D.prod cappedActualAtomValue=k := by rw [prodD]; simp [k,Nat.mul_assoc]
    have reg : ∀ p ∈ ({q}:Finset ℕ), (p,1)∈D ∧ p∉E := by
      intro p pp
      rw [mem_singleton.mp pp]
      exact ⟨mem_insert_self _ _,qData.2.2.1⟩
    have op' : (match (generalizing := false) opt with
        | none => D.image Prod.fst = {q} ∧ (⌊T⌋₊:ℝ) ≤ (M:ℝ)/↑(h*D.prod cappedActualAtomValue)
        | some f => D.image Prod.fst = insert f.1 {q} ∧ f∈D ∧ κ<cappedActualAtomPrice z f ∧
          (f.1∈E ∨ f.2≠1) ∧ cappedActualAtomValue f≤⌊T⌋₊ ∧
          (cappedActualAtomValue f:ℝ)≤(M:ℝ)/↑(h*D.prod cappedActualAtomValue)) := by rwa [kk]
    have H0 : cappedAdaptivePZero M A≤(M:ℝ)/↑(h*D.prod cappedActualAtomValue) := by
      rw [kk]
      exact scale.trans Hfloor
    have bc := compare A range lower s h ⌊T⌋₊ E {q} D opt κ z S' hp
      (kk.symm ▸ kM) Up H0 smooth prD di reg eData mass op' (kk.symm ▸ src')
    rw [kk] at bc
    have eq : ((cappedActualExactBank s M k U).filter
        (fun b => cappedAssemblyFirstRare M U b κ (⌊T⌋₊:ℕ) z E=opt)) =
        cappedActualExactBank s M k U ∩ B := by
      ext b
      have floorEq := capped_first_rare_floor_cutoff M U b κ T z E t0
      have prof (hb : b∈cappedActualExactBank s M k U) : slowActualProfile U b=h :=
        (capped_actual_exact_bank_profile_root D (q,1) s M h U b hp smooth
          (fun x hx => ⟨(mem_filter.mp (prD x hx).1).2,(prD x hx).2.1⟩)
          (mem_insert_self _ _) (by change 0<(1:ℕ); decide) di (kk.symm ▸ hb)).1
      constructor
      · intro hb
        obtain ⟨hb,floor⟩ := mem_filter.mp hb
        exact mem_inter.mpr ⟨hb,mem_filter.mpr ⟨(mem_filter.mp hb).1,prof hb,floorEq.trans floor⟩⟩
      · intro hb
        obtain ⟨hb,hB⟩ := mem_inter.mp hb
        exact mem_filter.mpr ⟨hb,floorEq.symm.trans (mem_filter.mp hB).2.2⟩
    change (1-ε)*(S'.card:ℝ) ≤ (1+ε)*(((cappedActualExactBank s M k U).filter
      (fun b => cappedAssemblyFirstRare M U b κ (⌊T⌋₊:ℕ) z E=opt)).card:ℝ) at bc
    rw [eq] at bc
    exact bc
  · have ee : S'=∅ := not_nonempty_iff_eq_empty.mp ne
    change (1-ε)*(S'.card:ℝ) ≤ _
    rw [ee,card_empty,Nat.cast_zero,mul_zero]
    positivity

set_option maxHeartbeats 850000 in
theorem capped_eventual_actual_unsaturated_source_transfer
    (ε : ℝ) (ep : 0 < ε) (e1 : ε < 1) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      ∀ (s h : ℕ) (E G S : Finset ℕ) (κ τ : ℝ) (z : ℕ→ℝ),
      let U := cappedAdaptiveU M A
      let C := exp (1+log 4/log 2-log (log 2)+2/log 2)
      let T := ((M:ℝ)/h)^(1/3:ℝ)
      let c := cappedActualLoad U z h
      let atms := fun a => cappedActualSignificantAtoms M U a κ z
      let rar := fun a => cappedAssemblyFirstRare M U a κ T z E
      let small := fun a => c+cappedAssemblyRarePrice z (rar a)
      let Y := fun a => c+(atms a).sum (cappedActualAtomPrice z)
      let Y₀ := fun b => c+((atms b)\ (cappedAssemblyLargeRareAtoms M U b κ T z E)).sum (cappedActualAtomPrice z)
      let I := (window s M).filter (fun b => slowActualProfile U b=h ∧ small b<1)
      0<h → 0<U → U≤M → 0≤τ →
      (∀ p : ℕ, p.Prime → p∣h → p≤U) →
      (∀ p ∈ primesTo M, 0≤z p ∧ z p≤1) →
      (∀ p ∈ E, p ∈ primesTo M ∧ U<p) →
      ((∑ p ∈ E, 1/(p:ℝ))+1/(U:ℝ) ≤ ε/(144*C)) →
      (∀ q ∈ G, q ∈ primesTo M ∧ U<q ∧ q∉E ∧ κ<z q) →
      (∀ p ∈ G, ∀ q ∈ G, ∀ J : Finset ℕ,
        J ⊆ G → (∀ a ∈ J, a ≤ q) → p*J.prod id*q ≤ M →
        z p+J.sum z ≤ 1+τ) →
      T ≥ cappedAdaptivePZero M A →
      (∀ a ∈ S, a ∈ window 0 M ∧ slowActualProfile U a=h ∧
        ((atms a).filter (fun p => p.1∈E ∨ p.2≠1)).card≤1 ∧
        cappedAssemblyLargeRareAtoms M U a κ T z E=∅ ∧
        (((atms a).filter (fun p => p.1∉E ∧ p.2=1)).image Prod.fst)⊆G ∧
        small a<1 ∧ 2<Y a) →
      (∑ a ∈ S, max (Y a-2) 0)≤
        ((1+ε)/(1-ε))*(∑ b ∈ I, max (Y₀ b-1) 0)+τ*(S.card:ℝ) := by
  classical
  filter_upwards [capped_eventual_fixed_unsaturated_marker_payment ε ep e1] with M pay
  intro A range lower s h E G S κ τ z U C T c atms rar small Y Y₀ I hp Up um τ0
    smooth price eData mass reg second scale source
  have t0 : 0≤T := Real.rpow_nonneg (by positivity) _
  have factor : 0 ≤ (1+ε)/(1-ε) := div_nonneg (by linarith) (by linarith)
  let F := S.image rar
  let SA (f : Option (ℕ×ℕ)) := S.filter (fun a => rar a=f)
  let TB (f : Option (ℕ×ℕ)) :=
    (window s M).filter (fun b => slowActualProfile U b=h ∧ rar b=f)
  let EValue (f : Option (ℕ×ℕ)) := cappedRareLabelValue f
  let G' (f : Option (ℕ×ℕ)) := G.filter (fun q => ¬q∣h*EValue f)
  let s' (f : Option (ℕ×ℕ)) := c+cappedAssemblyRarePrice z f
  have subI (f : Option (ℕ×ℕ)) (hf : f∈F) : TB f ⊆ I := by
    obtain ⟨a,ha,af⟩ := mem_image.mp hf
    intro b hb
    obtain ⟨bw,bh,bf⟩ := mem_filter.mp hb
    have sb : small b = small a := by
      change c+cappedAssemblyRarePrice z (rar b)=c+cappedAssemblyRarePrice z (rar a)
      rw [bf,af]
    exact mem_filter.mpr ⟨bw,bh,sb.symm ▸ (source a ha).2.2.2.2.2.1⟩
  have posAtom (b : ℕ) (p : ℕ×ℕ) (pS : p∈atms b) : 0≤cappedActualAtomPrice z p :=
    capped_actual_atom_price_nonneg M b z (fun p hp => (price p hp).1) p
      (mem_filter.mp (mem_filter.mp pS).1).1
  have lift (f : Option (ℕ×ℕ)) (b : ℕ) (hb : b∈TB f) :
      s' f+((G' f).filter (fun q => b.factorization q=1)).sum z ≤ Y₀ b := by
    let V := (atms b)\ (cappedAssemblyLargeRareAtoms M U b κ T z E)
    let Q := (G' f).filter (fun q => b.factorization q=1)
    let B := Q.image (fun q => (q,1))
    have bs : B ⊆ V := by
      intro u hu
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
      obtain ⟨g,fact⟩ := mem_filter.mp hq
      obtain ⟨qM,qU,qE,qsig⟩ := reg q (mem_filter.mp g).1
      have wp : cappedActualAtomPrice z (q,1) = z q := by
        simp [cappedActualAtomPrice,min_eq_left (price q qM).2]
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
        ⟨(mem_cappedActualAtoms M b (q,1)).mpr ⟨qM,by change 0<(1:ℕ); decide,fact⟩,qU⟩,
        wp.symm ▸ qsig⟩,fun ha => ((mem_filter.mp ha).2.1).elim qE (fun h => h rfl)⟩
    have bsum : B.sum (cappedActualAtomPrice z) = Q.sum z := by
      rw [sum_image (fun x _ y _ h => congrArg Prod.fst h)]
      apply sum_congr rfl
      intro q hq
      have hm := (reg q (mem_filter.mp (mem_filter.mp hq).1).1).1
      simp [cappedActualAtomPrice,min_eq_left (price q hm).2]
    have spec := capped_actual_first_rare_spec M U b κ T z E
    have bf : cappedAssemblyFirstRare M U b κ T z E=f := (mem_filter.mp hb).2.2
    rw [bf] at spec
    change c+cappedAssemblyRarePrice z f+Q.sum z ≤ c+V.sum (cappedActualAtomPrice z)
    cases f with
    | none =>
      change c+0+Q.sum z ≤ _
      rw [add_zero,← bsum]
      exact add_le_add_left (sum_le_sum_of_subset_of_nonneg bs
        (fun p hp _ => posAtom b p (mem_sdiff.mp hp).1)) _
    | some e =>
      obtain ⟨es,er,et⟩ := mem_filter.mp spec.1
      have ev : e∈V := mem_sdiff.mpr ⟨es,fun hh => (not_lt_of_ge et) (mem_filter.mp hh).2.2⟩
      have no : e∉B := by
        intro eb
        obtain ⟨q,hq,rfl⟩ := mem_image.mp eb
        have gg := reg q (mem_filter.mp (mem_filter.mp hq).1).1
        exact er.elim gg.2.2.1 (fun h => h rfl)
      have inV : insert e B ⊆ V := insert_subset ev bs
      have h := sum_le_sum_of_subset_of_nonneg inV
        (fun p hp _ => posAtom b p (mem_sdiff.mp hp).1)
      rw [sum_insert no,bsum] at h
      change c+cappedActualAtomPrice z e+Q.sum z ≤ _
      linarith only [h]
  have step (f : Option (ℕ×ℕ)) (hf : f∈F) :
      (∑ a ∈ SA f, max (Y a-2) 0) ≤
        ((1+ε)/(1-ε))*(∑ b ∈ TB f, max (Y₀ b-1) 0)+τ*((SA f).card:ℝ) := by
    obtain ⟨a,ha,af⟩ := mem_image.mp hf
    have su : s' f≤1 := (by rw [← af]; exact (source a ha).2.2.2.2.2.1 : s' f<1).le
    have od : (match (generalizing := false) f with
        | none => True
        | some a => a.1∈primesTo M ∧ U<a.1 ∧ 0<a.2 ∧
          κ<cappedActualAtomPrice z a ∧ (a.1∈E ∨ a.2≠1) ∧ (cappedActualAtomValue a:ℝ)≤T) := by
      have hh := capped_actual_first_rare_spec M U a κ T z E
      change cappedAssemblyFirstRare M U a κ T z E=f at af
      rw [af] at hh
      cases f with
      | none => trivial
      | some x =>
        obtain ⟨xs,xr,xt⟩ := mem_filter.mp hh.1
        obtain ⟨xv,xw⟩ := mem_filter.mp xs
        obtain ⟨xa,xu⟩ := mem_filter.mp xv
        have xd := (mem_cappedActualAtoms M a x).mp xa
        exact ⟨xd.1,xu,xd.2.1,xw,xr,xt⟩
    have witness (b : ℕ) (hb : b∈SA f) :
        ∃ q∈G' f, b∈cappedActualExactBank 0 M (h*EValue f*q) U ∧
          T≤(M:ℝ)/↑(h*EValue f*q) ∧ max (Y b-2) 0≤max (s' f+z q-1) 0+τ := by
      obtain ⟨bs,bf⟩ := mem_filter.mp hb
      obtain ⟨bw,bh,one,noLarge,regB,bu,bo⟩ := source b bs
      have w := capped_actual_unsaturated_singleton_source M U b κ τ z E G bw τ0
        (fun p h => (price p h).2)
      dsimp only at w
      rw [bh] at w
      -- The actual helper uses the M-cutoff smooth load, equal on a smooth profile.
      have ce : cappedActualLoad M z h = c := by
        have hh := capped_actual_smooth_profile_load_equal M U b um z
        rw [← capped_actual_profile_eq_smooth U b (mem_Ioc.mp bw).1,bh] at hh
        exact hh
      rw [ce] at w
      obtain ⟨q,qr,qf,qn,qb,qt,qpay⟩ := w one noLarge regB bu bo second
      change cappedAssemblyFirstRare M U b κ T z E=f at bf
      rw [bf] at qn qb qt qpay
      exact ⟨q,mem_filter.mpr ⟨regB qr,qn⟩,qb,qt,qpay⟩
    let sel (b : ℕ) := if hb : b∈SA f then (witness b hb).choose else 0
    have selData (b : ℕ) (hb : b∈SA f) :
        sel b∈G' f ∧ b∈cappedActualExactBank 0 M (h*EValue f*sel b) U ∧
          T≤(M:ℝ)/↑(h*EValue f*sel b) ∧ max (Y b-2) 0≤max (s' f+z (sel b)-1) 0+τ := by
      simpa only [sel,dif_pos hb] using (witness b hb).choose_spec
    have p := pay A range lower s h E (G' f) (SA f) f κ τ z Y sel hp Up su smooth eData mass
      (fun q hq => by
        obtain ⟨g,no⟩ := mem_filter.mp hq
        have r := reg q g
        exact ⟨r.1,r.2.1,r.2.2.1,no,(price q r.1).1⟩)
      od scale selData
    refine p.trans (add_le_add_right (mul_le_mul_of_nonneg_left (sum_le_sum ?_) factor) _)
    intro b hb
    exact max_le_max_right _ (sub_le_sub_right (lift f b hb) _)
  have pd : Set.PairwiseDisjoint (↑F : Set (Option (ℕ×ℕ))) TB := by
    intro f _ g _ fg
    apply disjoint_left.mpr
    intro b hf hg
    exact fg ((mem_filter.mp hf).2.2.symm.trans (mem_filter.mp hg).2.2)
  have tar : (∑ f ∈ F, ∑ b ∈ TB f, max (Y₀ b-1) 0) ≤
      ∑ b ∈ I, max (Y₀ b-1) 0 := by
    rw [← sum_biUnion pd]
    exact sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr subI) (fun _ _ _ => le_max_right _ _)
  have maps : ∀ a ∈ S, rar a∈F := fun a ha => mem_image.mpr ⟨a,ha,rfl⟩
  have card : (∑ f ∈ F, ((SA f).card:ℝ)) = S.card := by
    simpa only [sum_const,nsmul_eq_mul,mul_one,SA] using
      sum_fiberwise_of_maps_to maps (fun _ => (1:ℝ))
  have all := sum_le_sum (fun f hf => step f hf)
  rw [sum_add_distrib,← mul_sum,← mul_sum,card] at all
  rw [← sum_fiberwise_of_maps_to maps]
  exact all.trans (add_le_add_right (mul_le_mul_of_nonneg_left tar factor) _)

end Erdos708
