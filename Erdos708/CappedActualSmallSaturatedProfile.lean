import Erdos708.CappedActualSmallSaturated
import Erdos708.CappedActualOmittedTail
import Erdos708.CappedActualMarkerLabels

namespace Erdos708
open Finset Filter Real
noncomputable section

/-- §9 small-rare saturated source row: all included first-power roots
occur in actual exact-valuation source banks. The remaining price is at
most one, since at most one regular root can exceed the prescribed cut. -/
theorem capped_actual_small_saturated_source_row
    (M U h a : ℕ) (e : ℕ × ℕ) (κ T P₀ : ℝ) (z : ℕ → ℝ)
    (E : Finset ℕ) (hp : 0 < h)
    (base : a ∈ cappedActualExactBank 0 M h U)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ h → p ≤ U)
    (price : ∀ p ∈ primesTo M, z p ≤ 1)
    (one : ((cappedActualSignificantAtoms M U a κ z).filter
      (fun u => u.1 ∈ E ∨ u.2 ≠ 1)).card ≤ 1)
    (noLarge : cappedAssemblyLargeRareAtoms M U a κ T z E = ∅)
    (first : cappedAssemblyFirstRare M U a κ T z E = some e)
    (length : (max (cappedActualAtomValue e:ℝ) P₀)^2 ≤
      (M:ℝ)/↑(h*cappedActualAtomValue e)) :
    let S := cappedActualSignificantAtoms M U a κ z
    let R := (S.filter (fun u => u.1 ∉ E ∧ u.2=1)).image Prod.fst
    let k := h*cappedActualAtomValue e
    let W := (M:ℝ)/k
    let J := W/(max (cappedActualAtomValue e:ℝ) P₀)
    let c := cappedActualLoad U z h+cappedActualAtomPrice z e
    a ∈ cappedActualExactBank 0 M k U ∧
    ((R.prod id:ℕ):ℝ) ≤ W ∧
    (∀ q ∈ R.filter (fun q : ℕ => (q:ℝ) ≤ J),
      a ∈ cappedActualExactBank 0 M (k*q) U) ∧
    cappedActualLoad U z h+S.sum (cappedActualAtomPrice z) ≤
      c+1+∑ q ∈ R.filter (fun q : ℕ => (q:ℝ) ≤ J), z q := by
  classical
  intro S R k W J c
  let v := cappedActualAtomValue
  let G := S.filter (fun u => u.1 ∉ E ∧ u.2=1)
  have spec := capped_actual_first_rare_spec M U a κ T z E
  rw [first] at spec
  have er := (mem_filter.mp spec.1).2.1
  have es := (mem_filter.mp spec.1).1
  have en : e ∉ G := fun h => er.elim (mem_filter.mp h).2.1
    (fun ne => ne (mem_filter.mp h).2.2)
  have ea : insert e G ⊆ S := insert_subset es (filter_subset _ _)
  have ext : S ⊆ cappedActualExternalAtoms M U a := filter_subset _ _
  have act : S ⊆ cappedActualAtoms M a := ext.trans (filter_subset _ _)
  have fp (u : ℕ × ℕ) (hu : u ∈ S) :=
    (mem_cappedActualAtoms M a u).mp (act hu)
  have pp (u : ℕ × ℕ) (hu : u ∈ S) := (mem_filter.mp (fp u hu).1).2
  have val (u : ℕ × ℕ) (hu : u ∈ S) : 0 < v u := pow_pos (pp u hu).pos _
  have out (u : ℕ × ℕ) (hu : u ∈ S) : U < u.1 ∧ ¬u.1 ∣ h := by
    have big := (mem_filter.mp (ext hu)).2
    exact ⟨big,fun pd => (not_le_of_gt big) (smooth _ (pp u hu) pd)⟩
  have extend (D : Finset (ℕ × ℕ)) (dS : D ⊆ S) :=
    capped_actual_exact_bank_extend_omitted 0 M h U a D hp base (dS.trans act)
      (fun u hu => out u (dS hu))
  have gp (u : ℕ × ℕ) (hu : u ∈ G) : v u=u.1 := by
    simp [v,cappedActualAtomValue,(mem_filter.mp hu).2.2]
  have inj : Set.InjOn Prod.fst (↑G : Set (ℕ × ℕ)) := by
    intro u hu t ht eq
    apply Prod.ext eq
    exact ((mem_filter.mp (show u ∈ G from hu)).2.2).trans
      ((mem_filter.mp (show t ∈ G from ht)).2.2).symm
  have prod : G.prod v = R.prod id := by
    change G.prod v = (G.image Prod.fst).prod id
    rw [prod_image inj]
    exact prod_congr rfl gp
  have kpos : 0 < k := Nat.mul_pos hp (val e es)
  have all := extend (insert e G) ea
  have pos : 0 < h*(insert e G).prod v := Nat.mul_pos hp (prod_pos (fun u hu => val u (ea hu)))
  have hb := (capped_actual_exact_bank_mem_factorization 0 M _ U a pos).mp all
  have bpos : 0 < a := (mem_Ioc.mp hb.1).1
  have cap : k*R.prod id ≤ M := by
    have l := (Nat.le_of_dvd bpos hb.2.1).trans (show a ≤ M by simpa using (mem_Ioc.mp hb.1).2)
    rwa [prod_insert en,← mul_assoc,prod] at l
  have kr : (0:ℝ) < k := by exact_mod_cast kpos
  have size : ((R.prod id:ℕ):ℝ) ≤ W := by
    apply (le_div_iff₀ kr).mpr
    rw [mul_comm]
    exact_mod_cast cap
  refine ⟨?_,size,?_,?_⟩
  · simpa only [k,prod_singleton] using extend {e} (singleton_subset_iff.mpr es)
  · intro q hq
    have rq : q ∈ R := (mem_filter.mp hq).1
    obtain ⟨u,ug,uq⟩ := mem_image.mp rq
    have eq : v u=q := (gp u ug).trans uq
    have diff : e ≠ u := fun h => en (h ▸ ug)
    have pair : ({e,u} : Finset (ℕ × ℕ)) ⊆ S :=
      insert_subset es (singleton_subset_iff.mpr (mem_filter.mp ug).1)
    have ns : e ∉ ({u} : Finset (ℕ × ℕ)) := by simpa only [mem_singleton] using diff
    have bank := extend {e,u} pair
    rw [prod_insert ns,prod_singleton,← mul_assoc] at bank
    exact eq ▸ bank
  · let Q := max (v e:ℝ) P₀
    have Qp : 0 < Q := (show (0:ℝ) < v e by exact_mod_cast val e es).trans_le (le_max_left _ _)
    have QJ : Q ≤ J := (le_div_iff₀ Qp).mpr (by simpa only [pow_two] using length)
    have Jp : 0 < J := Qp.trans_le QJ
    have JW : W ≤ J^2 := by
      have eq : W = J*Q := by
        change W = (W/Q)*Q
        exact (div_mul_cancel₀ _ Qp.ne').symm
      conv_lhs => rw [eq]
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left QJ Jp.le
    have rp (q : ℕ) (hq : q ∈ R) : 0 < q := by
      obtain ⟨u,ug,rfl⟩ := mem_image.mp hq
      exact (pp u (mem_filter.mp ug).1).pos
    have rz (q : ℕ) (hq : q ∈ R) : z q ≤ 1 := by
      obtain ⟨u,ug,rfl⟩ := mem_image.mp hq
      exact price _ (fp u (mem_filter.mp ug).1).1
    have cut := capped_small_saturated_regular_cut R J W z Jp.le JW rp size rz
    have Ssum := capped_actual_source_small_rare_load M U a κ T z E one noLarge
    rw [first] at Ssum
    have reg : G.sum (cappedActualAtomPrice z) = R.sum z := by
      change G.sum (cappedActualAtomPrice z) = (G.image Prod.fst).sum z
      rw [sum_image inj]
      apply sum_congr rfl
      intro u hu
      have h := (mem_filter.mp hu).2.2
      have u1 := price _ (fp u (mem_filter.mp hu).1).1
      simp [cappedActualAtomPrice,h,min_eq_left u1]
    have split : R.sum z = (R.filter (fun q : ℕ => J < (q:ℝ))).sum z+
      (R.filter (fun q : ℕ => (q:ℝ) ≤ J)).sum z := by
      simpa only [not_lt] using (sum_filter_add_sum_filter_not R
        (fun q : ℕ => J < (q:ℝ)) z).symm
    change S.sum (cappedActualAtomPrice z) = cappedActualAtomPrice z e+G.sum (cappedActualAtomPrice z) at Ssum
    rw [Ssum,reg,split]
    dsimp [c]
    linarith only [cut]

/-- §9 fixed expanded saturated profile: convert the actual row bounds
to a common finite list of included singleton source banks. -/
theorem capped_actual_small_saturated_source_profile
    (M U h : ℕ) (A : Finset ℕ) (e : ℕ × ℕ)
    (κ T P₀ : ℝ) (z : ℕ → ℝ) (E : Finset ℕ) (hp : 0 < h)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ h → p ≤ U)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1)
    (rows : ∀ a ∈ A, a ∈ cappedActualExactBank 0 M h U ∧
      ((cappedActualSignificantAtoms M U a κ z).filter
        (fun u => u.1 ∈ E ∨ u.2 ≠ 1)).card ≤ 1 ∧
      cappedAssemblyLargeRareAtoms M U a κ T z E = ∅ ∧
      cappedAssemblyFirstRare M U a κ T z E = some e)
    (length : (max (cappedActualAtomValue e:ℝ) P₀)^2 ≤
      (M:ℝ)/↑(h*cappedActualAtomValue e)) :
    let k := h*cappedActualAtomValue e
    let W := (M:ℝ)/k
    let J := W/(max (cappedActualAtomValue e:ℝ) P₀)
    let c := cappedActualLoad U z h+cappedActualAtomPrice z e
    let Q := (primesTo M).filter (fun q : ℕ =>
      U < q ∧ q ∉ E ∧ κ < z q ∧ (q:ℝ) ≤ J ∧ q ≠ e.1)
    let Sbank := fun q : ℕ => A ∩ cappedActualExactBank 0 M (k*q) U
    A ⊆ cappedActualExactBank 0 M k U ∧
    (∀ a ∈ A, cappedActualLoad U z h+(cappedActualSignificantAtoms M U a κ z).sum
      (cappedActualAtomPrice z) ≤ c+1+∑ q ∈ Q, (if a ∈ Sbank q then z q else 0)) := by
  classical
  intro k W J c Q Sbank
  have raw (a : ℕ) (ha : a ∈ A) := capped_actual_small_saturated_source_row M U h a e κ T P₀ z E
    hp (rows a ha).1 smooth (fun p pp => (price p pp).2)
    (rows a ha).2.1 (rows a ha).2.2.1 (rows a ha).2.2.2 length
  refine ⟨fun a ha => (raw a ha).1,?_⟩
  intro a ha
  let S := cappedActualSignificantAtoms M U a κ z
  let R := (S.filter (fun u => u.1 ∉ E ∧ u.2=1)).image Prod.fst
  let G := R.filter (fun q : ℕ => (q:ℝ) ≤ J)
  have gs : G ⊆ Q := by
    intro q hq
    have qJ := (mem_filter.mp hq).2
    obtain ⟨u,ug,rfl⟩ := mem_image.mp (mem_filter.mp hq).1
    obtain ⟨us,notE,first⟩ := mem_filter.mp ug
    obtain ⟨ue,sig⟩ := mem_filter.mp us
    obtain ⟨ua,big⟩ := mem_filter.mp ue
    have pm := ((mem_cappedActualAtoms M a u).mp ua).1
    have sig' : κ < z u.1 := by
      exact sig.trans_le (by simp [cappedActualAtomPrice,first])
    have spec := capped_actual_first_rare_spec M U a κ T z E
    rw [(rows a ha).2.2.2] at spec
    have ee := (mem_filter.mp spec.1).1
    have rare := (mem_filter.mp spec.1).2.1
    have eatom := (mem_filter.mp (mem_filter.mp ee).1).1
    have ne : u.1 ≠ e.1 := by
      intro eq
      have exp : e.2=1 := ((mem_cappedActualAtoms M a e).mp eatom).2.2.symm.trans
        ((congrArg (fun p => a.factorization p) eq.symm).trans
          (((mem_cappedActualAtoms M a u).mp ua).2.2.trans first))
      exact rare.elim (fun h => notE (eq.symm ▸ h)) (fun h => h exp)
    exact mem_filter.mpr ⟨pm,big,notE,sig',qJ,ne⟩
  have exactMembership (q : ℕ) (hq : q ∈ G) : a ∈ Sbank q :=
    mem_inter.mpr ⟨ha,(raw a ha).2.2.1 q hq⟩
  have compare : G.sum z ≤ ∑ q ∈ Q, (if a ∈ Sbank q then z q else 0) := by
    calc
      _ = ∑ q ∈ G, (if a ∈ Sbank q then z q else 0) :=
        sum_congr rfl fun q hq => (if_pos (exactMembership q hq)).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg gs (fun q hq _ => by
        split_ifs
        · exact (price q (mem_filter.mp hq).1).1
        · exact le_rfl)
  exact (raw a ha).2.2.2.trans (add_le_add_left compare _)

theorem capped_actual_marker_some_real_compare (ε : ℝ) (ep : 0<ε) (e1 : ε≤1) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      ∀ (s h : ℕ) (T : ℝ) (E Q : Finset ℕ) (D : Finset (ℕ×ℕ))
        (e : ℕ×ℕ) (κ : ℝ) (z : ℕ→ℝ) (S : Finset ℕ),
      let k := h*D.prod cappedActualAtomValue
      let H := (M:ℝ)/k
      let U := cappedAdaptiveU M A
      let C := exp (1+log 4/log 2-log (log 2)+2/log 2)
      0<h → k≤M → 0<U → H ≥ cappedAdaptivePZero M A →
      (∀ p : ℕ, p.Prime → p∣h → p≤U) →
      (∀ x ∈ D, x.1 ∈ primesTo M ∧ U<x.1 ∧ 0<x.2) →
      Set.InjOn Prod.fst (↑D : Set (ℕ×ℕ)) →
      (∀ q ∈ Q, (q,1) ∈ D ∧ q ∉ E) →
      (∀ p ∈ E, p ∈ primesTo M ∧ U<p) →
      ((∑ p ∈ E, 1/(p:ℝ))+1/(U:ℝ) ≤ ε/(144*C)) →
      (D.image Prod.fst = insert e.1 Q ∧ e ∈ D ∧
        κ<cappedActualAtomPrice z e ∧ (e.1∈E ∨ e.2≠1) ∧
        (cappedActualAtomValue e:ℝ)≤T ∧ (cappedActualAtomValue e:ℝ)≤H) →
      S ⊆ cappedActualExactBank 0 M k U →
      (1-ε)*(S.card:ℝ) ≤ (1+ε)*
        (((cappedActualExactBank s M k U).filter
          (fun b => cappedAssemblyFirstRare M U b κ T z E=some e)).card:ℝ) := by
  filter_upwards [capped_actual_adaptive_forbidden_bank_relative ε ep,
    capped_marker_source_compare ε ep e1] with M bank compare
  intro A range lower s h T E Q D e κ z S k H U C hp km Up HH sm pr di reg Ee fee lbl src
  have powpr : ∀ x ∈ D, x.1.Prime ∧ 0<x.2 :=
    fun x hx => ⟨(mem_filter.mp (pr x hx).1).2,(pr x hx).2.2⟩
  have kp : 0<k := Nat.mul_pos hp (prod_pos (fun x hx => pow_pos (powpr x hx).1.pos _))
  apply compare A range lower k S _ kp km HH src
  let K := cappedActualAtomValue e
  let markers := cappedMarkerBankAtoms M U K E (D.image Prod.fst)
  have cut : (K:ℝ) ≤ H := lbl.2.2.2.2.2
  have data := capped_marker_label_data M U K h E D hp sm powpr cut
  have cap := (bank A range lower s k markers kp km HH data
    ((capped_marker_bank_mass M U K E (D.image Prod.fst) Up).trans fee)).1
  let raw := cappedActualExactBank s M k U
  let good := raw.filter (fun b => ∀ x ∈ markers, ¬x.1^x.2 ∣ b)
  let target := raw.filter (fun b => cappedAssemblyFirstRare M U b κ T z E=some e)
  change _ ≤ (good.card:ℝ) at cap
  change _ ≤ (target.card:ℝ)
  have incl : good ⊆ target := by
    intro b hb
    obtain ⟨rawb,ban⟩ := mem_filter.mp hb
    have bp : 0<b := by
      have := (mem_Ioc.mp (mem_filter.mp rawb).1).1
      omega
    have regs := capped_marker_label_regular_valuation M U s h b Q E D hp sm pr di reg rawb
    refine mem_filter.mpr ⟨rawb,?_⟩
    obtain ⟨bases,eh,eprice,erare,esmall,_⟩ := lbl
    have ee := pr e eh
    have ev := (capped_actual_exact_bank_profile_root D e s M h U b hp sm
      (fun x hx => ⟨(powpr x hx).1,(pr x hx).2.1⟩) eh ee.2.2 di rawb).2
    have eSmall : e ∈ cappedAssemblySmallRareAtoms M U b κ T z E :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
        ⟨(mem_cappedActualAtoms M b e).mpr ⟨ee.1,ee.2.2,ev⟩,ee.2.1⟩,eprice⟩,erare,esmall⟩
    apply capped_marker_bank_forces_first M U b κ T z E Q e bp Ee eSmall regs
    simpa only [markers,K,bases] using ban
  exact cap.trans (Nat.cast_le.mpr (card_le_card incl))


/-- An exact first-power singleton bank specializes its base bank. -/
theorem capped_actual_exact_bank_drop_external_prime
    (s M U k q b : ℕ) (kp : 0 < k) (pp : q.Prime) (qu : U < q) (out : ¬q ∣ k)
    (hb : b ∈ cappedActualExactBank s M (k*q) U) :
    b ∈ cappedActualExactBank s M k U := by
  obtain ⟨bw,kb,vals⟩ := (capped_actual_exact_bank_mem_factorization s M _ U b
    (Nat.mul_pos kp pp.pos)).mp hb
  apply (capped_actual_exact_bank_mem_factorization s M k U b kp).mpr
  refine ⟨bw,(dvd_mul_right k q).trans kb,fun p pP pd => ?_⟩
  have ne : p ≠ q := by
    intro eq
    subst p
    rcases pd with pd|pd
    · exact out pd
    · exact (not_le_of_gt qu) (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp pd).1))
  have eq := vals p pP (pd.imp (fun h => h.trans (dvd_mul_right k q)) id)
  rw [Nat.factorization_mul kp.ne' pp.ne_zero,Finsupp.add_apply,Nat.Prime.factorization pp,
    Finsupp.single_eq_of_ne ne.symm,add_zero] at eq
  exact eq
/-- §9 small-rare geometry at the original real cubic cutoff. No
rounding is used in the expanded profile or singleton cut. -/
theorem capped_small_rare_real_cut_geometry (N e P₀ : ℝ)
    (Np : 0 < N) (ep : 0 < e)
    (small : e ≤ Real.exp (Real.log N/3))
    (pSmall : P₀ ≤ Real.exp (Real.log N/3)) :
    (max e P₀)^2 ≤ N/e ∧
    max e P₀ ≤ Real.sqrt (N/e) ∧
    ∀ q : ℝ, 0 < q → q ≤ (N/e)/max e P₀ → max e P₀ ≤ (N/e)/q := by
  let T := Real.exp (Real.log N/3)
  have Tp : 0 < T := Real.exp_pos _
  have QT : max e P₀ ≤ T := max_le small pSmall
  have Qp : 0 < max e P₀ := ep.trans_le (le_max_left _ _)
  have cube : T^3 = N := by
    dsimp [T]
    rw [← Real.exp_nat_mul,show ((3:ℕ):ℝ)*(Real.log N/3)=Real.log N by ring,Real.exp_log Np]
  have sq : (max e P₀)^2 ≤ N/e := by
    apply (le_div_iff₀ ep).mpr
    calc
      _ ≤ T^2*T := mul_le_mul (pow_le_pow_left₀ Qp.le QT 2) small ep.le (sq_nonneg _)
      _ = _ := by rw [← pow_succ,cube]
  refine ⟨sq,Real.le_sqrt_of_sq_le sq,?_⟩
  intro q qp hq
  exact (le_div_iff₀ qp).mpr (by rw [mul_comm]; exact (le_div_iff₀ Qp).mp hq)
/-- §9 quantitative small-rare saturated transfer at a fixed expanded
profile. The source bank and each regular exact singleton bank are
compared independently, then charged additively to the target hinge. -/
theorem capped_actual_small_saturated_profile_transfer (ε : ℝ)
    (ep : 0 < ε) (e1 : ε ≤ 1) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*Real.log (M:ℝ) →
      (Real.log (Real.log (Real.log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let U := cappedAdaptiveU M A
      let P₀ := cappedAdaptivePZero M A
      ∀ (s h : ℕ) (S : Finset ℕ) (e : ℕ × ℕ)
        (κ T : ℝ) (z : ℕ → ℝ) (E : Finset ℕ),
      let k := h*cappedActualAtomValue e
      let c := cappedActualLoad U z h+cappedActualAtomPrice z e
      let I := (cappedActualExactBank s M k U).filter
        (fun b => cappedAssemblyFirstRare M U b κ T z E=some e)
      0<h → 0<U → 1≤c →
      (∀ p : ℕ, p.Prime → p∣h → p≤U) →
      (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) →
      (∀ p ∈ E, p ∈ primesTo M ∧ U<p) →
      ((∑ p ∈ E, 1/(p:ℝ))+1/(U:ℝ) ≤
        ε/(144*Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2))) →
      e.1 ∈ primesTo M → U<e.1 → 0<e.2 →
      κ<cappedActualAtomPrice z e → (e.1∈E ∨ e.2≠1) → (cappedActualAtomValue e:ℝ)≤T →
      1 ≤ max (cappedActualAtomValue e:ℝ) P₀ →
      (max (cappedActualAtomValue e:ℝ) P₀)^2 ≤ (M:ℝ)/k →
      (∀ a ∈ S, a ∈ cappedActualExactBank 0 M h U ∧
        ((cappedActualSignificantAtoms M U a κ z).filter
          (fun u => u.1 ∈ E ∨ u.2 ≠ 1)).card ≤ 1 ∧
        cappedAssemblyLargeRareAtoms M U a κ T z E = ∅ ∧
        cappedAssemblyFirstRare M U a κ T z E = some e) →
      let Y := fun b => cappedActualLoad U z h+(cappedActualSignificantAtoms M U b κ z).sum (cappedActualAtomPrice z)
      let Y₀ := fun b => cappedActualLoad U z h+
        ((cappedActualSignificantAtoms M U b κ z)\(cappedAssemblyLargeRareAtoms M U b κ T z E)).sum (cappedActualAtomPrice z)
      ((1-ε)/(1+ε))*(∑ b∈S,max (Y b-2) 0)≤∑ b∈I,max (Y₀ b-1) 0 := by
  classical
  filter_upwards [capped_actual_marker_some_real_compare ε ep e1] with M compare
  intro A range lower U P₀ s h S e κ T z E k c I hp Up sat smooth price Ee fee eM eU eJ
    eprice erare esmall cut1 geom rows Y Y₀
  let v := cappedActualAtomValue
  let W := (M:ℝ)/k
  let B := max (v e:ℝ) P₀
  let J := W/B
  let Q := (primesTo M).filter (fun q : ℕ => U<q ∧ q∉E ∧ κ<z q ∧ (q:ℝ)≤J ∧ q≠e.1)
  let src := fun q : ℕ => S ∩ cappedActualExactBank 0 M (k*q) U
  let tgt := fun q : ℕ => (cappedActualExactBank s M (k*q) U).filter
    (fun b => cappedAssemblyFirstRare M U b κ T z E=some e)
  let α := (1-ε)/(1+ε)
  have apr := (mem_filter.mp eM).2
  have ep' : 0<v e := pow_pos apr.pos _
  have kp : 0<k := Nat.mul_pos hp ep'
  have kr : (0:ℝ)<k := by exact_mod_cast kp
  have Bp : 0<B := by linarith only [cut1]
  have BW : B ≤ W := by
    have := mul_le_mul_of_nonneg_right cut1 Bp.le
    nlinarith only [geom,this]
  have fromH (d : ℕ) (dp : 0<d) (big : B≤(M:ℝ)/d) : d ≤ M := by
    have dr : (0:ℝ)<d := by exact_mod_cast dp
    have := (le_div_iff₀ dr).mp (cut1.trans big)
    rw [one_mul] at this
    exact_mod_cast this
  have source := capped_actual_small_saturated_source_profile M U h S e κ T P₀ z E hp smooth price rows geom
  have info (q : ℕ) (hq : q ∈ Q) := mem_filter.mp hq
  have prime (q : ℕ) (hq : q ∈ Q) := (mem_filter.mp (info q hq).1).2
  have diff (q : ℕ) (hq : q ∈ Q) : e.1 ≠ q := (info q hq).2.2.2.2.2.symm
  have lower' (q : ℕ) (hq : q ∈ Q) : B ≤ (M:ℝ)/↑(k*q) := by
    have qr : 0<(q:ℝ) := by exact_mod_cast (prime q hq).pos
    rw [Nat.cast_mul,div_mul_eq_div_div]
    exact (le_div_iff₀ qr).mpr (by rw [mul_comm]; exact (le_div_iff₀ Bp).mp (info q hq).2.2.2.2.1)
  have qout (q : ℕ) (hq : q ∈ Q) : ¬q ∣ k := by
    intro hd
    rcases (prime q hq).dvd_mul.mp hd with hd|hd
    · exact (not_le_of_gt (info q hq).2.1) (smooth q (prime q hq) hd)
    · have hq' := (prime q hq).dvd_of_dvd_pow hd
      exact diff q hq (((Nat.prime_dvd_prime_iff_eq (prime q hq) apr).mp hq').symm)
  have incl (q : ℕ) (hq : q ∈ Q) : tgt q ⊆ I := by
    intro b hb
    obtain ⟨hb,lab⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨capped_actual_exact_bank_drop_external_prime s M U k q b kp
      (prime q hq) (info q hq).2.1 (qout q hq) hb,lab⟩
  have facts (q : ℕ) (hq : q ∈ Q) :
      let D := ({e,(q,1)} : Finset (ℕ × ℕ))
      D.image Prod.fst=insert e.1 {q} ∧ e ∈ D ∧ (q,1) ∈ D ∧
      (∀ a ∈ D, a.1 ∈ primesTo M ∧ U<a.1 ∧ 0<a.2) ∧
      Set.InjOn Prod.fst (↑D : Set (ℕ×ℕ)) ∧ (h*D.prod v=k*q) := by
    intro D
    have d : e ≠ (q,1) := fun h => diff q hq (congrArg Prod.fst h)
    refine ⟨by simp [D],by simp [D],by simp [D],?_,?_,?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact ⟨eM,eU,eJ⟩
      · rw [mem_singleton.mp ha]
        exact ⟨(info q hq).1,(info q hq).2.1,by change 0<1; decide⟩
    · intro a ha w hw eq
      change a.1=w.1 at eq
      rcases mem_insert.mp ha with h|h <;> rcases mem_insert.mp hw with b|b
      · exact h.trans b.symm
      · exact False.elim (diff q hq (by simpa only [h,mem_singleton.mp b] using eq))
      · exact False.elim (diff q hq (by simpa only [mem_singleton.mp h,b] using eq.symm))
      · exact (mem_singleton.mp h).trans (mem_singleton.mp b).symm
    · have n : e ∉ ({(q,1)} : Finset (ℕ × ℕ)) := by simpa only [mem_singleton] using d
      change h*({e,(q,1)}:Finset (ℕ×ℕ)).prod v=k*q
      rw [prod_insert n,prod_singleton,← mul_assoc]
      simp only [v,cappedActualAtomValue,pow_one,k]
  have simBase : (1-ε)*(S.card:ℝ) ≤ (1+ε)*(I.card:ℝ) := by
    have kEq : h*({e}:Finset (ℕ×ℕ)).prod v=k := by simp [k,v]
    have cc := compare A range lower s h T E ∅ {e} e κ z S
    simp only [prod_singleton] at cc
    apply cc hp (fromH k kp BW) Up ((le_max_right _ _).trans BW) smooth
    · intro u hu; rw [mem_singleton.mp hu]; exact ⟨eM,eU,eJ⟩
    · intro u hu w hw _
      exact (mem_singleton.mp hu).trans (mem_singleton.mp hw).symm
    · simp
    · exact Ee
    · exact fee
    · exact ⟨by simp,by simp,eprice,erare,esmall,(le_max_left _ _).trans BW⟩
    · exact source.1
  have simReg (q : ℕ) (hq : q ∈ Q) : (1-ε)*((src q).card:ℝ) ≤ (1+ε)*((tgt q).card:ℝ) := by
    obtain ⟨bas,ee,qr,pr,inj,eq⟩ := facts q hq
    have lowQ := lower' q hq
    have cc := compare A range lower s h T E {q} {e,(q,1)} e κ z (src q)
    dsimp only at cc
    rw [eq] at cc
    apply cc hp (fromH (k*q) (Nat.mul_pos kp (prime q hq).pos) lowQ) Up
      ((le_max_right _ _).trans lowQ) smooth pr inj
    · intro r hr
      rw [mem_singleton.mp hr]
      exact ⟨qr,(info q hq).2.2.1⟩
    · exact Ee
    · exact fee
    · exact ⟨bas,ee,eprice,erare,esmall,(le_max_left _ _).trans lowQ⟩
    · exact fun b hb => (mem_inter.mp hb).2
  have tgtPoint (b : ℕ) (hb : b ∈ I) :
      c+∑ q ∈ Q, (if b ∈ tgt q then z q else 0) ≤ Y₀ b := by
    let V := (cappedActualSignificantAtoms M U b κ z)\(cappedAssemblyLargeRareAtoms M U b κ T z E)
    let L := Q.filter (fun q => b ∈ tgt q)
    let atom (q : ℕ) : ℕ × ℕ := (q,1)
    have esp := capped_actual_first_rare_spec M U b κ T z E
    rw [(mem_filter.mp hb).2] at esp
    have eb : e ∈ V := mem_sdiff.mpr ⟨(mem_filter.mp esp.1).1,fun el =>
      (not_lt_of_ge esmall) (mem_filter.mp el).2.2⟩
    have lbl (q : ℕ) (hq : q ∈ L) : atom q ∈ V := by
      obtain ⟨hq,bt⟩ := mem_filter.mp hq
      have ⟨bas,ee,qr,pr,inj,eq⟩ := facts q hq
      have bank : b ∈ cappedActualExactBank s M (h*({e,(q,1)}:Finset (ℕ×ℕ)).prod v) U := by
        rw [eq]
        exact (mem_filter.mp bt).1
      have vq := (capped_actual_exact_bank_profile_root ({e,(q,1)} : Finset (ℕ×ℕ)) (q,1)
        s M h U b hp smooth (fun x hx => ⟨(mem_filter.mp (pr x hx).1).2,(pr x hx).2.1⟩)
        qr (by change 0<1; decide) inj bank).2
      have ats : atom q ∈ cappedActualAtoms M b := (mem_cappedActualAtoms M b (atom q)).mpr
        ⟨(info q hq).1,by change 0<1; decide,vq⟩
      have wq : cappedActualAtomPrice z (atom q)=z q := by
        simp [atom,cappedActualAtomPrice,min_eq_left (price q (info q hq).1).2]
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ats,(info q hq).2.1⟩,
        by rw [wq]; exact (info q hq).2.2.2.1⟩,?_⟩
      intro rare
      exact ((mem_filter.mp rare).2.1).elim (info q hq).2.2.1 (fun h => h rfl)
    have nr : e ∉ L.image atom := by
      intro h
      obtain ⟨q,hq,eq⟩ := mem_image.mp h
      exact diff q (mem_filter.mp hq).1 (congrArg Prod.fst eq |>.symm)
    have sub : insert e (L.image atom) ⊆ V := insert_subset eb (by
      intro x hx; obtain ⟨q,hq,rfl⟩ := mem_image.mp hx; exact lbl q hq)
    have dd := sum_le_sum_of_subset_of_nonneg sub (fun x hx _ =>
      capped_actual_atom_price_nonneg M b z (fun p pp => (price p pp).1) x
        (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hx).1).1).1)
    rw [sum_insert nr,sum_image (fun x _ y _ eq => congrArg Prod.fst eq)] at dd
    have eq (q : ℕ) (hq : q ∈ L) : cappedActualAtomPrice z (atom q)=z q := by
      simp [atom,cappedActualAtomPrice,min_eq_left (price q (info q (mem_filter.mp hq).1).1).2]
    rw [sum_congr rfl eq,sum_filter] at dd
    exact (by dsimp only [c,Y₀]; linarith only [dd])
  apply capped_small_saturated_profile_credit S I Q src tgt c α z Y Y₀ sat
    (div_nonneg (by linarith) (by linarith)) (fun q hq => (price q (info q hq).1).1)
    (fun q _ => inter_subset_left) incl source.2 tgtPoint
  · exact (div_mul_eq_mul_div _ _ _).trans_le ((div_le_iff₀ (by linarith : 0<1+ε)).mpr (by
      rw [mul_comm (I.card:ℝ)]; exact simBase))
  · intro q hq
    exact (div_mul_eq_mul_div _ _ _).trans_le ((div_le_iff₀ (by linarith : 0<1+ε)).mpr (by
      rw [mul_comm ((tgt q).card:ℝ)]; exact simReg q hq))

/-- §9: the retained exact h-profiles have sufficiently long quotient
for the real small-rare cutoff to dominate the sieve threshold P₀. -/
theorem capped_actual_adaptive_small_rare_cutoff :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*Real.log (M:ℝ) →
      (60:ℝ)^2*(Real.log (Real.log (Real.log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      ∀ h : ℕ, 0<h → (M:ℝ)^(1/5:ℝ) ≤ (M:ℝ)/h →
      cappedAdaptivePZero M A ≤ Real.exp (Real.log ((M:ℝ)/h)/3) := by
  filter_upwards [eventually_ge_atTop (2:ℕ),capped_actual_adaptive_bank_geometry,
    capped_actual_adaptive_lower_scales 60 (by norm_num)] with M hm geo lowScale
  intro A high low h hp scale
  have fine : (Real.log (Real.log (Real.log (M:ℝ))))^2 ≤ cappedAdaptiveT M A :=
    by nlinarith only [low,sq_nonneg (Real.log (Real.log (Real.log (M:ℝ))))]
  have m1 : (1:ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have ep : 1 ≤ cappedAdaptiveEll M A := by
    have := (geo A high fine (cappedAdaptivePZero M A) le_rfl).2.2.1
    linarith only [this]
  have Fp : 60 ≤ cappedAdaptiveF M A := (lowScale A low).1
  have F0 : 0 ≤ cappedAdaptiveF M A := by linarith
  have tail : cappedAdaptiveKappa M A/4 ≤ (1/15:ℝ) := by
    have ef : (60:ℝ) ≤ cappedAdaptiveEll M A*cappedAdaptiveF M A :=
      Fp.trans (by simpa using mul_le_mul_of_nonneg_right ep F0)
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<60) ef
    change cappedAdaptiveKappa M A≤1/60 at h
    linarith only [h]
  have Np : 0<(M:ℝ)/h := (Real.rpow_pos_of_pos (zero_lt_one.trans m1) _).trans_le scale
  calc
    _ ≤ (M:ℝ)^(1/15:ℝ) := Real.rpow_le_rpow_of_exponent_le m1.le tail
    _ = ((M:ℝ)^(1/5:ℝ))^(1/3:ℝ) := by
      rw [← Real.rpow_mul (zero_lt_one.trans m1).le]; congr 1 <;> norm_num
    _ ≤ ((M:ℝ)/h)^(1/3:ℝ) := Real.rpow_le_rpow (by positivity) scale (by norm_num)
    _ = _ := by rw [Real.rpow_def_of_pos Np]; congr 1 <;> ring
/-- §9: sum the quantitative saturated payment over all actual first rare
labels of one fixed retained smooth profile. Distinct labels do not reuse
any target hinge. -/
theorem capped_actual_small_saturated_fixed_h (ε : ℝ)
    (ep : 0 < ε) (e1 : ε ≤ 1) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*Real.log (M:ℝ) →
      (60:ℝ)^2*(Real.log (Real.log (Real.log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let U := cappedAdaptiveU M A
      ∀ (s h : ℕ) (S : Finset ℕ) (κ : ℝ) (z : ℕ → ℝ) (E : Finset ℕ),
      let T := Real.exp (Real.log ((M:ℝ)/h)/3)
      let X := cappedActualLoad U z h
      let F := fun b => cappedAssemblyFirstRare M U b κ T z E
      let D := fun b => cappedActualSignificantAtoms M U b κ z
      let Y := fun b => X+(D b).sum (cappedActualAtomPrice z)
      let Y₀ := fun b => X+((D b)\(cappedAssemblyLargeRareAtoms M U b κ T z E)).sum (cappedActualAtomPrice z)
      let I := (window s M).filter (fun b => slowActualProfile U b=h ∧
        1≤X+cappedAssemblyRarePrice z (F b))
      0<h → X<1 →
      (M:ℝ)^(1/5:ℝ) ≤ (M:ℝ)/h →
      (∀ p : ℕ, p.Prime → p∣h → p≤U) →
      (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) →
      (∀ p ∈ E, p ∈ primesTo M ∧ U<p) →
      ((∑ p ∈ E, 1/(p:ℝ))+1/(U:ℝ) ≤
        ε/(144*Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2))) →
      (∀ a ∈ S, a ∈ cappedActualExactBank 0 M h U ∧
        ((D a).filter (fun u => u.1 ∈ E ∨ u.2 ≠ 1)).card ≤ 1 ∧
        cappedAssemblyLargeRareAtoms M U a κ T z E = ∅ ∧
        1≤X+cappedAssemblyRarePrice z (F a)) →
      ((1-ε)/(1+ε))*(∑ b∈S,max (Y b-2) 0)≤∑ b∈I,max (Y₀ b-1) 0 := by
  classical
  filter_upwards [capped_actual_adaptive_small_rare_cutoff,capped_actual_adaptive_bank_geometry,
    eventually_ge_atTop (2:ℕ),capped_actual_small_saturated_profile_transfer ε ep e1]
    with M geom adaptive hm transfer
  intro A high low U s h S κ z E T X F D Y Y₀ I hp Xu cap sm price Ee fee rows
  let P₀ := cappedAdaptivePZero M A
  let P := insert none
      ((S.biUnion (fun b => cappedAssemblySmallRareAtoms M U b κ T z E)).image some)
  let src (o : Option (ℕ×ℕ)) := S.filter (fun b => F b=o)
  let v := cappedActualAtomValue
  let tgt (o : Option (ℕ×ℕ)) := match o with
    | none => ∅
    | some e => (cappedActualExactBank s M (h*v e) U).filter (fun b => F b=some e)
  let α := (1-ε)/(1+ε)
  have fine : (Real.log (Real.log (Real.log (M:ℝ))))^2 ≤ cappedAdaptiveT M A :=
    by nlinarith only [low,sq_nonneg (Real.log (Real.log (Real.log (M:ℝ))))]
  have Up : 0 < U := by
    have hu := (adaptive A high fine P₀ le_rfl).1
    omega
  have P16 : 16 ≤ P₀ := (adaptive A high fine P₀ le_rfl).2.2.2.1
  have mpos : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have Npos : 0 < (M:ℝ)/h := div_pos mpos (by exact_mod_cast hp)
  have cut := geom A high low h hp cap
  have srcPart : Set.PairwiseDisjoint (↑P : Set (Option (ℕ×ℕ))) src ∧ P.biUnion src=S :=
    capped_actual_first_rare_partition S M U κ T z E
  have tgtPart : Set.PairwiseDisjoint (↑P : Set (Option (ℕ×ℕ))) tgt := by
    intro o ho o' ho' ne
    cases o with
    | none => exact disjoint_empty_left _
    | some e =>
      cases o' with
      | none => exact disjoint_empty_right _
      | some e' =>
        apply disjoint_left.mpr
        intro b hb hb'
        exact ne ((mem_filter.mp hb).2.symm.trans (mem_filter.mp hb').2)
  have stats (e : ℕ×ℕ) (he : some e ∈ P) :
      ∃ a∈S, F a=some e ∧ e ∈ cappedAssemblySmallRareAtoms M U a κ T z E := by
    have im : some e ∈ ((S.biUnion (fun b => cappedAssemblySmallRareAtoms M U b κ T z E)).image some) :=
      (mem_insert.mp he).resolve_left (by simp)
    obtain ⟨x,hx,xe⟩ := mem_image.mp im
    have xe' : x=e := Option.some.inj xe
    subst x
    obtain ⟨a,ha,eh⟩ := mem_biUnion.mp hx
    refine ⟨a,ha,?_,eh⟩
    have labs := capped_actual_first_rare_spec M U a κ T z E
    cases eq : F a with
    | none =>
        change cappedAssemblyFirstRare M U a κ T z E=none at eq
        rw [eq] at labs
        rw [labs] at eh
        exact False.elim (not_mem_empty _ eh)
    | some f =>
        change cappedAssemblyFirstRare M U a κ T z E=some f at eq
        rw [eq] at labs
        have rare (y : ℕ×ℕ) (hy : y ∈ cappedAssemblySmallRareAtoms M U a κ T z E) :
            y ∈ (D a).filter (fun u => u.1 ∈ E ∨ u.2 ≠ 1) := by
          exact mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.1⟩
        have same := card_le_one.mp (rows a ha).2.1 f (rare f labs.1) e (rare e eh)
        exact congrArg some same
  have targetIn (o : Option (ℕ×ℕ)) (ho : o ∈ P) : tgt o ⊆ I := by
    cases o with
    | none => exact empty_subset _
    | some e =>
      intro b hb
      obtain ⟨a,ha,lab,eh⟩ := stats e ho
      have ⟨es,er,et⟩ := mem_filter.mp eh
      have ue := (mem_filter.mp es).1
      have ub := (mem_filter.mp ue).1
      have ⟨eM,eJ,_⟩ := (mem_cappedActualAtoms M a e).mp ub
      have root := capped_actual_exact_bank_profile_root ({e}:Finset (ℕ×ℕ)) e s M h U b hp sm
        (by intro x hx; rw [mem_singleton.mp hx]; exact ⟨(mem_filter.mp eM).2,(mem_filter.mp ue).2⟩)
        (mem_singleton_self e) eJ
        (by intro x hx y hy _; exact (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)
        (by simpa only [prod_singleton] using (mem_filter.mp hb).1)
      refine mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).1,root.1,?_⟩
      have sat := (rows a ha).2.2.2
      rw [lab] at sat
      rw [(mem_filter.mp hb).2]
      exact sat
  have pay (o : Option (ℕ×ℕ)) (ho : o ∈ P) :
      α*(∑ b∈src o,max (Y b-2) 0)≤∑ b∈tgt o,max (Y₀ b-1) 0 := by
    cases o with
    | none =>
      have se : src none=∅ := by
        apply not_nonempty_iff_eq_empty.mp
        rintro ⟨b,hb⟩
        obtain ⟨bs,lab⟩ := mem_filter.mp hb
        have sat := (rows b bs).2.2.2
        rw [lab] at sat
        simp only [cappedAssemblyRarePrice,add_zero] at sat
        exact (not_le_of_gt Xu) sat
      simp only [se, sum_empty,mul_zero,tgt,le_refl]
    | some e =>
      obtain ⟨a,ha,lab,eh⟩ := stats e ho
      have ⟨es,er,et⟩ := mem_filter.mp eh
      have ⟨ue,eprice⟩ := mem_filter.mp es
      have ⟨ub,eU⟩ := mem_filter.mp ue
      have ⟨eM,eJ,_⟩ := (mem_cappedActualAtoms M a e).mp ub
      have ve : (0:ℝ)<v e := by
        exact_mod_cast (show 0<v e from pow_pos (mem_filter.mp eM).2.pos _)
      have sq := (capped_small_rare_real_cut_geometry ((M:ℝ)/h) (v e:ℝ) P₀ Npos ve et cut).1
      have len : (max (v e:ℝ) P₀)^2 ≤ (M:ℝ)/↑(h*v e) := by
        simpa only [Nat.cast_mul,div_mul_eq_div_div] using sq
      have sat := (rows a ha).2.2.2
      rw [lab] at sat
      simpa only [tgt,Y,Y₀,α] using
        transfer A high fine s h (src (some e)) e κ T z E hp Up sat sm price Ee fee
          eM eU eJ eprice er et
          ((by norm_num : (1:ℝ)≤16).trans (P16.trans (le_max_right _ _))) len
          (by
            intro b hb
            obtain ⟨bs,lab⟩ := mem_filter.mp hb
            obtain ⟨bank,one,large,_⟩ := rows b bs
            exact ⟨bank,one,large,lab⟩)
  calc
    _ = ∑ o∈P, α*(∑ b∈src o,max (Y b-2) 0) := by
      rw [← mul_sum,← sum_biUnion srcPart.1,srcPart.2]
    _ ≤ ∑ o∈P, ∑ b∈tgt o,max (Y₀ b-1) 0 := sum_le_sum pay
    _ ≤ _ := by
      rw [← sum_biUnion tgtPart]
      exact sum_le_sum_of_subset_of_nonneg
        (fun b hb => by
          obtain ⟨o,ho,hb⟩ := mem_biUnion.mp hb
          exact targetIn o ho hb)
        (fun _ _ _ => le_max_right _ _)


end
end Erdos708
