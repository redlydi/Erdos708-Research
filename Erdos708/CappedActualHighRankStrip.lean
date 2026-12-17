import Erdos708.CappedAdaptiveRootCredit
import Erdos708.CappedActualHighRankAnchor

namespace Erdos708
open Finset Filter
/-- The selected exact atom label retains the small-profile load and every
selected capped weight. -/
theorem capped_actual_exact_label_load (M U h : ℕ) (D : Finset (ℕ × ℕ)) (z : ℕ → ℝ)
    (hp : 0 < h) (smooth : ∀ p : ℕ, p.Prime → p ∣ h → p ≤ U)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p)
    (outside : ∀ a ∈ D, a.1 ∈ primesTo M ∧ U < a.1 ∧ 0 < a.2)
    (inj : Set.InjOn Prod.fst (↑D : Set (ℕ × ℕ))) :
    cappedActualLoad M z h + D.sum (cappedActualAtomPrice z) ≤
      cappedActualLoad M z (h*D.prod cappedActualAtomValue) := by
  classical
  let d := D.prod cappedActualAtomValue
  let H := cappedActualAtoms M h
  have pr (a : ℕ × ℕ) (ha : a ∈ D) := (mem_filter.mp (outside a ha).1).2
  have dp : 0 < d := prod_pos (fun a ha => pow_pos (pr a ha).pos _)
  have vf (p : ℕ) : (h*d).factorization p = h.factorization p + d.factorization p := by
    rw [Nat.factorization_mul hp.ne' dp.ne',Finsupp.add_apply]
  have small (a : ℕ × ℕ) (ha : a ∈ H) : a.1 ≤ U := by
    obtain ⟨pm,jp,eq⟩ := (mem_cappedActualAtoms M h a).mp ha
    have pp := (mem_filter.mp pm).2
    exact smooth _ pp ((pp.dvd_iff_one_le_factorization hp.ne').mpr (by omega))
  have hs : H ⊆ cappedActualAtoms M (h*d) := by
    intro a ha
    obtain ⟨pm,jp,eq⟩ := (mem_cappedActualAtoms M h a).mp ha
    have dz := capped_actual_atom_product_valuation_absent D a.1 pr (fun x hx he => by
      have := (outside x hx).2.1
      have := small a ha
      omega)
    exact (mem_cappedActualAtoms M (h*d) a).mpr ⟨pm,jp,by rw [vf,dz,add_zero,eq]⟩
  have ds : D ⊆ cappedActualAtoms M (h*d) := by
    intro a ha
    obtain ⟨pm,big,jp⟩ := outside a ha
    have hz : h.factorization a.1 = 0 := Nat.factorization_eq_zero_of_not_dvd
      (fun he => (not_le_of_gt big) (smooth _ (pr a ha) he))
    exact (mem_cappedActualAtoms M (h*d) a).mpr ⟨pm,jp,by
      rw [vf,hz,zero_add,capped_actual_atom_product_valuation D a pr inj ha]⟩
  have dis : Disjoint H D := disjoint_left.mpr
    (fun a ah ad => (not_le_of_gt (outside a ad).2.1) (small a ah))
  rw [← capped_actual_atom_load M h z, ← sum_union dis,← capped_actual_atom_load M (h*d) z]
  exact sum_le_sum_of_subset_of_nonneg (union_subset hs ds)
    (fun a ha _ => capped_actual_atom_price_nonneg M (h*d) z price a ha)

theorem capped_actual_high_rank_normalize_square (M h U k d q : ℕ)
    (hp : 0 < h) (up : 0 < U) (qp : 0 < q) (qd : q ∣ d) (depth : 4200 ≤ k)
    (large : h*U^k*d^2 ≤ M*q) :
    d^2 ≤ (M/(h*U^4200))*q := by
  set F := h*U^4200
  have Fp : 0 < F := Nat.mul_pos hp (Nat.pow_pos up)
  obtain ⟨e,he⟩ := dvd_trans qd (dvd_pow_self d (by decide : (2:ℕ) ≠ 0))
  have g : F*d^2 ≤ M*q :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left h (Nat.pow_le_pow_right up depth))).trans large
  rw [he, ← mul_left_comm] at g
  have eM : F*e ≤ M := Nat.le_of_mul_le_mul_left (by simpa [mul_comm M q] using g) qp
  have eN : e ≤ M/F := (Nat.le_div_iff_mul_le Fp).mpr (by simpa [mul_comm] using eM)
  rw [he]
  simpa [mul_comm] using Nat.mul_le_mul_left q eN

/-- §7 fixed high-full-rank strip, before the asymptotic Stirling substitution.
The family is constructed from one selected exact label per actual source row.
The anchor pool and the omitted-tail pool need not coincide. -/
theorem capped_actual_high_rank_strip_credit :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*Real.log (M:ℝ) →
      (Real.log (Real.log (Real.log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let U := cappedAdaptiveU M A
      ∀ (s R k j : ℕ) (T : Finset ℕ) (P Q : Finset (ℕ × ℕ))
        (z : ℕ → ℝ) (δ θ : ℝ),
      0 < δ → δ ≤ 1 → 0 < θ → 4200 ≤ k → j < k →
      (∀ p ∈ primesTo M, 0 ≤ z p) →
      (∀ a ∈ P, a.1 ∈ primesTo M ∧ U < a.1 ∧ 0 < a.2) →
      T ⊆ window 0 M →
      (∀ b ∈ T,
        let S := cappedActualExternalAtoms M U b
        let h := slowActualProfile U b
        let w := cappedActualAtomPrice z
        S ⊆ Q ∧
        (∀ a ∈ S, θ ≤ w a → a ∈ P) ∧ S.card ≤ R ∧
        cappedActualLoad M z h < 1 ∧
        2+δ < cappedActualLoad M z h+S.sum w ∧
        (k:ℝ) ≤ δ/64*S.card ∧
        (∀ L ⊆ S, (L.filter (fun a => w a < θ)).sum w ≤ δ/64)) →
      let C := 72*Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
      let μ := ∑ e ∈ Q, 1/(cappedActualAtomValue e:ℝ)
      let σ := δ/4
      (T.card:ℝ) ≤
        ((C*(μ^j/(j.factorial:ℝ)))*
          (C*(2:ℝ)^R*Real.exp (∑ p ∈ P, (1:ℝ)/cappedActualAtomValue p)/(1/4:ℝ)^2)*
          ((1+σ)/σ)/θ)*
        (∑ b ∈ (window s M).filter (fun b => cappedActualLoad M z (slowActualProfile U b) < 1),
          max (cappedActualLoad M z b-1) 0) := by
  classical
  filter_upwards [capped_actual_adaptive_common_root_credit_transfer,capped_actual_adaptive_bank_geometry]
    with M transfer geometry
  intro A range lower U s R k j T P Q z δ θ dp du tp depth extra price pr source inputs C μ σ
  obtain ⟨hu,_,_,_,_,_,_⟩ := geometry A range lower (cappedAdaptivePZero M A) le_rfl
  have up : 0 < U := by omega
  let h := slowActualProfile U
  let S := cappedActualExternalAtoms M U
  let w := cappedActualAtomPrice z
  let v := cappedActualAtomValue
  let Base := ℕ × (ℕ × ℕ)
  let N (key : Base) := M/(key.1*U^4200)
  have bp (b : ℕ) (hb : b ∈ T) : 0 < b := (mem_Ioc.mp (source hb)).1
  have prof (b : ℕ) (hb : b ∈ T) := slowActualProfile_spec U b (bp b hb)
  have sm (b : ℕ) (hb : b ∈ T) (p : ℕ) (pp : p.Prime) (pd : p ∣ h b) : p ≤ U :=
    Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ((prof b hb).2.2.1 p pp pd)).1)
  have sourceBank (b : ℕ) (hb : b ∈ T) : b ∈ cappedActualExactBank 0 M (h b) U := by
    refine mem_filter.mpr ⟨source hb,(prof b hb).2.1,?_,(prof b hb).2.2.2⟩
    by_contra hn
    obtain ⟨p,pp,ph,pq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact (prof b hb).2.2.2 p ((prof b hb).2.2.1 p pp ph) pq
  have ex (b : ℕ) (hb : b ∈ T) :
      ∃ (D : Finset (ℕ × ℕ)) (q : ℕ × ℕ),
      D ⊆ S b ∧ q ∈ D ∧ 1+σ < cappedActualLoad M z (h b)+D.sum w ∧
      (∀ a ∈ D, θ ≤ w a) ∧
      h b*U^k*(D.prod v)^2 ≤ M*v q ∧
      b ∈ cappedActualExactBank 0 M (h b*D.prod v) U ∧
      ∃ E ∈ Q.powersetCard j, ∃ a : ℕ × ℕ, a ∉ E ∧
        insert a E ⊆ cappedActualAtoms M b ∧
        (∀ e ∈ insert a E, U < e.1 ∧ ¬e.1 ∣ h b*D.prod v) := by
    obtain ⟨sq,_,_,hu1,over,quota,light⟩ := inputs b hb
    have sa : S b ⊆ cappedActualAtoms M b := filter_subset _ _
    have out (a : ℕ × ℕ) (ha : a ∈ S b) : U < a.1 ∧ ¬a.1 ∣ h b := by
      have gt := (mem_filter.mp ha).2
      have ap := (mem_filter.mp ((mem_cappedActualAtoms M b a).mp (sa ha)).1).2
      exact ⟨gt,fun pd => (not_le_of_gt gt) (sm b hb _ ap pd)⟩
    obtain ⟨D,ds,q,qd,lo,ws,bd,bk,tail⟩ :=
      capped_actual_high_rank_pruned_anchor M U (h b) b k j (S b) Q w (cappedActualLoad M z (h b))
        δ θ (prof b hb).1 (sourceBank b hb) sa sq out
        (fun a ha => capped_actual_atom_price_nonneg M b z price a (sa ha))
        (sum_nonneg (fun p pp => le_min (mul_nonneg (price p pp) (Nat.cast_nonneg _)) (by norm_num)))
        hu1 dp du over quota light extra
    exact ⟨D,q,ds,qd,lo,(fun a ha => (ws a ha).1),bd,bk,tail⟩
  let D (b : ℕ) : Finset (ℕ × ℕ) := if hb : b ∈ T then (ex b hb).choose else ∅
  let q (b : ℕ) : ℕ × ℕ := if hb : b ∈ T then (ex b hb).choose_spec.choose else (0,0)
  let key (b : ℕ) : Base := (h b,q b)
  have info (b : ℕ) (hb : b ∈ T) :
      D b ⊆ S b ∧ q b ∈ D b ∧ 1+σ < cappedActualLoad M z (h b)+(D b).sum w ∧
      (∀ a ∈ D b, θ ≤ w a) ∧
      h b*U^k*((D b).prod v)^2 ≤ M*v (q b) ∧
      b ∈ cappedActualExactBank 0 M (h b*(D b).prod v) U ∧
      ∃ E ∈ Q.powersetCard j, ∃ a : ℕ × ℕ, a ∉ E ∧
        insert a E ⊆ cappedActualAtoms M b ∧
        (∀ e ∈ insert a E, U < e.1 ∧ ¬e.1 ∣ h b*(D b).prod v) := by
    simpa only [D,q,dif_pos hb] using (ex b hb).choose_spec.choose_spec
  let J := T.image key
  let F (i : Base) := (T.filter (fun b => key b = i)).image D
  have anchorPool (b : ℕ) (hb : b ∈ T) : D b ⊆ P := fun a ha =>
    (inputs b hb).2.1 a ((info b hb).1 ha) ((info b hb).2.2.2.1 a ha)
  have keys (i : Base) (hi : i ∈ J) : 0 < i.1 ∧ i.1*U^4200*N i ≤ M ∧ i.2 ∈ P ∧
      (∀ p : ℕ, p.Prime → p ∣ i.1 → p ≤ U) ∧ θ ≤ w i.2 ∧ cappedActualLoad M z i.1 < 1 := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    have pos := (prof b hb).1
    refine ⟨pos,?_,anchorPool b hb (info b hb).2.1,sm b hb,
      (info b hb).2.2.2.1 _ (info b hb).2.1,(inputs b hb).2.2.2.1⟩
    exact Nat.mul_div_le M _
  have fam (i : Base) (hi : i ∈ J) (E : Finset (ℕ × ℕ)) (he : E ∈ F i) :
      E ⊆ P ∧ E.card ≤ R ∧ i.2 ∈ E ∧ (E.prod v)^2 ≤ N i*v i.2 ∧
      Set.InjOn Prod.fst (↑E : Set (ℕ × ℕ)) ∧ 1+σ ≤ cappedActualLoad M z (i.1*E.prod v) := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp he
    have hb' : b ∈ T.filter (fun b => key b = i) := hb
    obtain ⟨bt,ki⟩ := mem_filter.mp hb'
    subst i
    clear hb hb'
    rename' bt => hb
    obtain ⟨ds,root,load,_,sq,_,_⟩ := info b hb
    have pool := anchorPool b hb
    have qp : 0 < v (q b) := pow_pos (mem_filter.mp (pr _ (pool root)).1).2.pos _
    have inj := (capped_actual_exact_root_load M b z (D b) price (fun a ha =>
      (mem_cappedActualAtoms M b a).mp ((mem_filter.mp (ds ha)).1))).1
    refine ⟨pool,(card_le_card ds).trans (inputs b hb).2.2.1,root,
      capped_actual_high_rank_normalize_square M (h b) U k _ _ (prof b hb).1 up qp (dvd_prod_of_mem _ root) depth sq,
      inj,load.le.trans ?_⟩
    exact capped_actual_exact_label_load M U (h b) (D b) z (prof b hb).1
      (sm b hb) price (fun a ha => pr a (pool ha)) inj
  let V := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
  let H (i : Base) := (M:ℝ)/i.1*V
  let coeff := C*(μ^j/(j.factorial:ℝ))
  have demand : (T.card:ℝ) ≤ coeff * ∑ i ∈ J, H i*∑ E ∈ F i, (1:ℝ)/(E.prod v:ℕ) := by
    apply capped_actual_root_assignment_demand T J F key D H coeff
      (fun b hb => ⟨mem_image_of_mem key hb,mem_image_of_mem D (mem_filter.mpr ⟨hb,rfl⟩)⟩)
    intro i hi E he
    let B := T.filter (fun b => key b = i ∧ D b = E)
    have kp : 0 < i.1*E.prod v :=
      Nat.mul_pos (keys i hi).1 (prod_pos (fun a ha => pow_pos
        (mem_filter.mp (pr a ((fam i hi E he).1 ha)).1).2.pos _))
    have bs : B ⊆ cappedActualExactBank 0 M (i.1*E.prod v) U := by
      intro b hb
      obtain ⟨bt,bk,bl⟩ := mem_filter.mp hb
      have actual := (info b bt).2.2.2.2.2.1
      rw [bl, show h b = i.1 from congrArg Prod.fst bk] at actual
      exact actual
    have tail (b : ℕ) (hb : b ∈ B) :
        ∃ L ∈ Q.powersetCard j, ∃ a : ℕ × ℕ, a ∉ L ∧
          insert a L ⊆ cappedActualAtoms M b ∧
          (∀ e ∈ insert a L, U < e.1 ∧ ¬e.1 ∣ i.1*E.prod v) := by
      obtain ⟨bt,bk,bl⟩ := mem_filter.mp hb
      have actual := (info b bt).2.2.2.2.2.2
      rw [bl,show h b = i.1 from congrArg Prod.fst bk] at actual
      exact actual
    have sel := capped_actual_omitted_tail_selberg_factorial M (i.1*E.prod v) U j B Q kp hu bs tail
    refine sel.trans_eq ?_
    change C*((M:ℝ)/↑(i.1*E.prod v)*V)*(μ^j/(j.factorial:ℝ)) = _
    dsimp [coeff,H]
    rw [Nat.cast_mul,div_mul_eq_div_div]
    ring
  exact transfer A range lower s R T J P F N z σ θ coeff
    (by dsimp [σ]; positivity) tp (by positivity) price pr keys fam demand


end Erdos708
