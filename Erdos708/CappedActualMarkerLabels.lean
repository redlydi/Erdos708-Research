import Erdos708.CappedActualMarkerBank
import Erdos708.CappedActualRootCredit

namespace Erdos708
open Finset Filter Real
noncomputable section

theorem capped_marker_label_data (M U K h : ℕ) (E : Finset ℕ) (D : Finset (ℕ×ℕ))
    (hp : 0<h) (smooth : ∀ p : ℕ, p.Prime → p∣h → p≤U)
    (pr : ∀ x ∈ D, x.1.Prime ∧ 0<x.2)
    (sz : (K:ℝ) ≤ (M:ℝ)/↑(h*D.prod cappedActualAtomValue))
    (x : ℕ×ℕ) (hx : x ∈ cappedMarkerBankAtoms M U K E (D.image Prod.fst)) :
    let k := h*D.prod cappedActualAtomValue
    x.1.Prime ∧ U<x.1 ∧ 0<x.2 ∧ k.Coprime (x.1^x.2) ∧
        1 ≤ (M:ℝ)/↑(k*(x.1^x.2):ℕ) := by
  classical
  let d := D.prod cappedActualAtomValue
  let k := h*d
  have dp : 0<d := prod_pos (fun p pp => pow_pos (pr p pp).1.pos _)
  have kp := Nat.mul_pos hp dp
  obtain ⟨px,ext,pos,out,small⟩ :
    x.1.Prime ∧ U<x.1 ∧ 0<x.2 ∧ x.1∉D.image Prod.fst ∧ x.1^x.2≤K := by
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      obtain ⟨hp,hu,hd,hk⟩ := mem_filter.mp hp
      exact ⟨(mem_filter.mp (mem_inter.mp hp).2).2,hu,by positivity,hd,by simpa using hk⟩
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      obtain ⟨hp,hu,hd,hk⟩ := mem_filter.mp hp
      exact ⟨(mem_filter.mp hp).2,hu,by positivity,hd,hk⟩
  have nd : ¬x.1∣k := by
    intro hx
    rcases px.dvd_mul.mp hx with hh|hd
    · exact (not_le_of_gt ext) (smooth _ px hh)
    · obtain ⟨y,hy,hd⟩ := (px.prime.dvd_finset_prod_iff cappedActualAtomValue).mp hd
      have he := (Nat.prime_dvd_prime_iff_eq px (pr y hy).1).mp (px.dvd_of_dvd_pow hd)
      exact out (mem_image.mpr ⟨y,hy,he.symm⟩)
  have co : k.Coprime (x.1^x.2) := ((px.coprime_iff_not_dvd.mpr nd).symm).pow_right _
  have Kp : (0:ℝ) < k := Nat.cast_pos.mpr kp
  have b := (le_div_iff₀ Kp).mp sz
  exact ⟨px,ext,pos,co,(le_div_iff₀ (by exact_mod_cast Nat.mul_pos kp (pow_pos px.pos _))).mpr (by
    rw [one_mul,Nat.cast_mul,mul_comm (k:ℝ)]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast small) Kp.le).trans b)⟩

theorem capped_marker_label_target_valuation (M U s h b T : ℕ) (κ : ℝ) (z : ℕ→ℝ)
    (E : Finset ℕ) (D : Finset (ℕ×ℕ)) (e : ℕ×ℕ)
    (hp : 0<h) (smooth : ∀ p : ℕ, p.Prime → p∣h → p≤U)
    (pr : ∀ x ∈ D, x.1 ∈ primesTo M ∧ U<x.1 ∧ 0<x.2)
    (di : Set.InjOn Prod.fst (↑D : Set (ℕ×ℕ)))
    (eh : e ∈ D) (price : κ < cappedActualAtomPrice z e)
    (rare : e.1∈E ∨ e.2≠1) (small : cappedActualAtomValue e ≤ T)
    (hb : b∈cappedActualExactBank s M (h*D.prod cappedActualAtomValue) U) :
    e ∈ cappedAssemblySmallRareAtoms M U b κ T z E := by
  have ee := pr e eh
  have ev := (capped_actual_exact_bank_profile_root D e s M h U b hp smooth
    (fun x hx => ⟨(mem_filter.mp (pr x hx).1).2,(pr x hx).2.1⟩) eh ee.2.2 di hb).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨(mem_cappedActualAtoms M b e).mpr ⟨ee.1,ee.2.2,ev⟩,ee.2.1⟩,price⟩,rare,by exact_mod_cast small⟩


theorem capped_marker_label_regular_valuation (M U s h b : ℕ)
    (Q E : Finset ℕ) (D : Finset (ℕ×ℕ))
    (hp : 0<h) (smooth : ∀ p : ℕ, p.Prime → p∣h → p≤U)
    (pr : ∀ x ∈ D, x.1 ∈ primesTo M ∧ U<x.1 ∧ 0<x.2)
    (di : Set.InjOn Prod.fst (↑D : Set (ℕ×ℕ)))
    (reg : ∀ q ∈ Q, (q,1) ∈ D ∧ q ∉ E)
    (hb : b∈cappedActualExactBank s M (h*D.prod cappedActualAtomValue) U) :
    ∀ q ∈ Q, q ∉ E ∧ b.factorization q=1 := by
  intro q hq
  obtain ⟨qd,qe⟩ := reg q hq
  exact ⟨qe,(capped_actual_exact_bank_profile_root D (q,1) s M h U b hp smooth
    (fun x hx => ⟨(mem_filter.mp (pr x hx).1).2,(pr x hx).2.1⟩)
    qd (by change 0<1; decide) di hb).2⟩

theorem capped_marker_source_compare (ε : ℝ) (ep : 0<ε) (e1 : ε≤1) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      ∀ (k : ℕ) (S T : Finset ℕ), 0<k → k≤M →
      let H := (M:ℝ)/k
      let U := cappedAdaptiveU M A
      let Pu := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
      H ≥ cappedAdaptivePZero M A →
      S ⊆ cappedActualExactBank 0 M k U →
      (1-ε)*(H*Pu) ≤ (T.card:ℝ) →
      (1-ε)*(S.card:ℝ) ≤ (1+ε)*(T.card:ℝ) := by
  filter_upwards [capped_actual_adaptive_forbidden_bank_relative ε ep] with M bank
  intro A range lower k S T kp km H U Pu HH source target
  have B := (bank A range lower 0 k ∅ kp km HH (by simp) (by simp; positivity)).2
  have b : ((cappedActualExactBank 0 M k U).card:ℝ) ≤ (1+ε)*(H*Pu) := by
    change (((cappedActualExactBank 0 M k U).filter (fun b => ∀ x ∈ (∅ : Finset (ℕ×ℕ)), ¬x.1^x.2 ∣ b)).card:ℝ) ≤ (1+ε)*(H*Pu) at B
    simpa only [not_mem_empty, false_implies, implies_true, filter_true_of_mem] using B
  exact (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (card_le_card source)).trans b) (by linarith)).trans
    ((by ring : (1-ε)*((1+ε)*(H*Pu))=(1+ε)*((1-ε)*(H*Pu))).le.trans
      (mul_le_mul_of_nonneg_left target (by linarith)))


theorem capped_actual_marker_label_compare (ε : ℝ) (ep : 0<ε) (e1 : ε≤1) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      ∀ (s h T : ℕ) (E Q : Finset ℕ) (D : Finset (ℕ×ℕ))
        (label : Option (ℕ×ℕ)) (κ : ℝ) (z : ℕ→ℝ) (S : Finset ℕ),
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
      (match label with
        | none => D.image Prod.fst = Q ∧ (T:ℝ) ≤ H
        | some e => D.image Prod.fst = insert e.1 Q ∧ e ∈ D ∧
          κ<cappedActualAtomPrice z e ∧ (e.1∈E ∨ e.2≠1) ∧
          cappedActualAtomValue e≤T ∧ (cappedActualAtomValue e:ℝ) ≤ H) →
      S ⊆ cappedActualExactBank 0 M k U →
      (1-ε)*(S.card:ℝ) ≤ (1+ε)*
        (((cappedActualExactBank s M k U).filter
          (fun b => cappedAssemblyFirstRare M U b κ T z E=label)).card:ℝ) := by
  filter_upwards [capped_actual_adaptive_forbidden_bank_relative ε ep,
    capped_marker_source_compare ε ep e1] with M bank compare
  intro A range lower s h T E Q D label κ z S k H U C hp km Up HH sm pr di reg Ee fee lbl src
  have powpr : ∀ x ∈ D, x.1.Prime ∧ 0<x.2 :=
    fun x hx => ⟨(mem_filter.mp (pr x hx).1).2,(pr x hx).2.2⟩
  have kp : 0<k := Nat.mul_pos hp (prod_pos (fun x hx => pow_pos (powpr x hx).1.pos _))
  apply compare A range lower k S _ kp km HH src
  let K := label.elim T cappedActualAtomValue
  let markers := cappedMarkerBankAtoms M U K E (D.image Prod.fst)
  have cut : (K:ℝ) ≤ H := by
    cases label with
    | none => exact lbl.2
    | some e => exact lbl.2.2.2.2.2
  have data := capped_marker_label_data M U K h E D hp sm powpr cut
  have cap := (bank A range lower s k markers kp km HH data
    ((capped_marker_bank_mass M U K E (D.image Prod.fst) Up).trans fee)).1
  let raw := cappedActualExactBank s M k U
  let good := raw.filter (fun b => ∀ x ∈ markers, ¬x.1^x.2 ∣ b)
  let target := raw.filter (fun b => cappedAssemblyFirstRare M U b κ T z E=label)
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
    cases label with
    | none =>
      apply capped_marker_bank_forces_none M U b T κ T z E Q bp le_rfl Ee regs
      simpa only [markers,K,Option.elim_none,lbl.1] using ban
    | some e =>
      obtain ⟨base,eh,eprice,erare,esmall,_⟩ := lbl
      apply capped_marker_bank_forces_first M U b κ T z E Q e bp Ee
        (capped_marker_label_target_valuation M U s h b T κ z E D e hp sm pr di eh eprice erare esmall rawb) regs
      simpa only [markers,K,Option.elim_some,base] using ban
  exact cap.trans (Nat.cast_le.mpr (card_le_card incl))


theorem capped_actual_unfiltered_source_compare (ε : ℝ) (ep : 0<ε) (e1 : ε≤1) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      ∀ (s k : ℕ) (S : Finset ℕ), 0<k → k≤M →
      let H := (M:ℝ)/k
      let U := cappedAdaptiveU M A
      H ≥ cappedAdaptivePZero M A →
      S ⊆ cappedActualExactBank 0 M k U →
      (1-ε)*(S.card:ℝ) ≤ (1+ε)*((cappedActualExactBank s M k U).card:ℝ) := by
  filter_upwards [capped_actual_adaptive_forbidden_bank_relative ε ep,
    capped_marker_source_compare ε ep e1] with M bank compare
  intro A range lower s k S kp km H U HH source
  apply compare A range lower k S _ kp km HH source
  have B := (bank A range lower s k ∅ kp km HH (by simp) (by simp; positivity)).1
  change _ ≤ (((cappedActualExactBank s M k U).filter
    (fun b => ∀ x ∈ (∅ : Finset (ℕ×ℕ)), ¬x.1^x.2 ∣ b)).card:ℝ) at B
  simpa only [not_mem_empty, false_implies, implies_true, filter_true_of_mem] using B

end
end Erdos708
