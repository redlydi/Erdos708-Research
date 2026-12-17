import Erdos708.CappedActualAggregateRootCredit
import Erdos708.CappedActualLowRankAnchor
import Erdos708.CappedActualLowRankBudget
import Erdos708.CappedActualLowBoundaryScales

namespace Erdos708
open Finset Filter Real
noncomputable section

/-- §7 low total rank: select exact anchor families from actual
canonical source rows, perform the localized full-cofactor count on
each fibre, and spend the actual unsaturated target hinge. Only a
common-root second moment of the selected type remains as input. -/
theorem capped_actual_adaptive_low_rank_credit (D k ε : ℝ)
    (Dn : 0≤D) (kn : 0≤k) (ep : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      ∀ (s R r : ℕ) (T : Finset ℕ) (z : ℕ→ℝ) (σ K : ℝ),
      0<σ → 0≤K → 0<r →
      (∀ p∈primesTo M, 0≤z p) →
      T⊆window 0 M →
      let ell := cappedAdaptiveEll M A
      let U := cappedAdaptiveU M A
      let κ := cappedAdaptiveKappa M A
      let P := cappedSourceSignificantPool M U κ z
      (r:ℝ)≤D*log ell → 2≤log (M:ℝ)/(30*(r:ℝ)) →
      (∀ b∈T,
        let h := slowActualProfile U b
        let W := cappedActualExternalAtoms M U b
        let S := cappedActualSignificantAtoms M U b κ z
        (M:ℝ)^(1/5:ℝ)≤(M:ℝ)/h ∧ W.card≤r ∧ S.card≤R ∧
        cappedActualLoad M z h<1 ∧
        2+2*σ < cappedActualLoad M z h+S.sum (cappedActualAtomPrice z)) →
      (∀ (h : ℕ) (q : ℕ×ℕ) (F : Finset (Finset (ℕ×ℕ))), 0<h →
        q∈P → (∀ p : ℕ, p.Prime → p∣h → p≤U) →
        (M:ℝ)^(1/5:ℝ)≤(M:ℝ)/h →
        (∀ E∈F, E⊆P ∧ E.card≤R ∧ q∈E ∧
          (E.prod cappedActualAtomValue)^2≤(M/h)*cappedActualAtomValue q ∧
          (E.prod cappedActualAtomValue)^3≤(M/h)^2 ∧
          Set.InjOn Prod.fst (↑E : Set (ℕ×ℕ))) →
        let V := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
        let banks := fun E : Finset (ℕ×ℕ) =>
          cappedActualExactBank s M (h*E.prod cappedActualAtomValue) U
        let S := ((M:ℝ)/h*V)*∑ E∈F, (1:ℝ)/(E.prod cappedActualAtomValue:ℕ)
        ((1/4:ℝ)*S)^2≤((F.biUnion banks).card:ℝ)*(K*S)) →
      (T.card:ℝ) ≤
        (ε*ell^(-k)*(K/(1/4:ℝ)^2)*((1+σ)/σ)/κ)*
          (∑ b ∈ (window s M).filter (fun b => cappedActualLoad M z (slowActualProfile U b)<1),
            max (cappedActualLoad M z b-1) 0) := by
  classical
  filter_upwards [capped_actual_low_rank_cofactor_uniform D k ε Dn kn ep,
    capped_actual_adaptive_low_boundary_scales,capped_actual_adaptive_bank_geometry,
    capped_actual_adaptive_external_pool_mass,capped_actual_adaptive_lower_scales 1 le_rfl] with M cof scales geom mass lowerSc
  intro A range lower s R r T z σ K sp Kn rp price src ell U κ P rough room inputs second
  let h := slowActualProfile U
  let v := cappedActualAtomValue
  let w := cappedActualAtomPrice z
  let Q := cappedSourceExternalPool M U
  let Base := ℕ × (ℕ×ℕ)
  let V := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
  let H (i : Base) := (M:ℝ)/i.1*V
  let coeff := ε*ell^(-k)
  obtain ⟨hu,lu,e21,_,_,_,_⟩ := geom A range lower (cappedAdaptivePZero M A) le_rfl
  have ellp : 0<ell := (by norm_num : (0:ℝ)<21).trans_le e21
  have lo : log (U:ℝ)≤cappedAdaptiveV M A := by
    have Up : (0:ℝ)<U := Nat.cast_pos.mpr (by omega)
    simpa only [log_exp] using log_le_log Up (Nat.floor_le (exp_pos (cappedAdaptiveV M A)).le)
  have kp : 0<κ := by
    change 0<1/(ell*cappedAdaptiveF M A)
    have ff : 1≤cappedAdaptiveF M A := (lowerSc A (by simpa only [one_pow,one_mul] using lower)).1
    exact one_div_pos.mpr (mul_pos ellp (zero_lt_one.trans_le ff))
  have Psub : P⊆Q := filter_subset _ _
  have prQ (a : ℕ×ℕ) (ap : a∈Q) :
      a.1∈primesTo M ∧ U<a.1 ∧ 0<a.2 := by
    obtain ⟨pp,out,pos,_⟩ := (capped_source_external_pool_mem M U a).mp ap
    exact ⟨pp,out,pos⟩
  have prP (a : ℕ×ℕ) (ap : a∈P) : a.1∈primesTo M ∧ U<a.1 ∧ 0<a.2 :=
    prQ a (Psub ap)
  have bp (b : ℕ) (hb : b∈T) := (mem_Ioc.mp (src hb)).1
  have prof (b : ℕ) (hb : b∈T) := slowActualProfile_spec U b (bp b hb)
  have smooth (b : ℕ) (hb : b∈T) (p : ℕ) (pp : p.Prime) (pd : p∣h b) : p≤U :=
    Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ((prof b hb).2.2.1 p pp pd)).1)
  have ex (b : ℕ) (hb : b∈T) :
      ∃ (E : Finset (ℕ×ℕ)) (q : ℕ×ℕ),
      E⊆cappedActualSignificantAtoms M U b κ z ∧ q∈E ∧
      1+σ<cappedActualLoad M z (h b)+E.sum w ∧ E.card≤R ∧
      (E.prod v)^2≤(M/h b)*v q ∧ (E.prod v)^3≤(M/h b)^2 ∧
      b∈cappedActualExactBank 0 M (h b*E.prod v) U ∧
      ∃ L⊆Q, L.card≤r ∧ L.prod v=b/(h b*E.prod v) := by
    obtain ⟨_,wr,sr,un,ol⟩ := inputs b hb
    obtain ⟨E,sub,q,qE,res⟩ :=
      capped_actual_low_total_rank_anchor M U b R r κ σ z (src hb) price sp wr sr un ol
    exact ⟨E,q,sub,qE,res⟩
  let D (b : ℕ) := if hb : b∈T then (ex b hb).choose else ∅
  let q (b : ℕ) : ℕ×ℕ := if hb : b∈T then (ex b hb).choose_spec.choose else (0,0)
  let key (b : ℕ) : Base := (h b,q b)
  let J := T.image key
  let F (i : Base) := (T.filter (fun b => key b=i)).image D
  have info (b : ℕ) (hb : b∈T) :
      D b⊆cappedActualSignificantAtoms M U b κ z ∧ q b∈D b ∧
      1+σ<cappedActualLoad M z (h b)+(D b).sum w ∧ (D b).card≤R ∧
      ((D b).prod v)^2≤(M/h b)*v (q b) ∧ ((D b).prod v)^3≤(M/h b)^2 ∧
      b∈cappedActualExactBank 0 M (h b*(D b).prod v) U ∧
      ∃ L⊆Q, L.card≤r ∧ L.prod v=b/(h b*(D b).prod v) := by
    simpa only [D,q,dif_pos hb] using (ex b hb).choose_spec.choose_spec
  have DS (b : ℕ) (hb : b∈T) : D b⊆P := by
    intro a ap
    obtain ⟨ex,sig⟩ := mem_filter.mp ((info b hb).1 ap)
    exact mem_filter.mpr ⟨capped_actual_external_atoms_subset_pool M U b (src hb) ex,sig⟩
  have keyData (i : Base) (hi : i∈J) :
      0 < i.1 ∧ i.2 ∈ P ∧ (∀ p : ℕ, p.Prime → p ∣ i.1 → p≤U) ∧
      κ≤w i.2 ∧ cappedActualLoad M z i.1 < 1 := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    have i := info b hb
    have qr := DS b hb i.2.1
    exact ⟨(prof b hb).1,qr,smooth b hb,(mem_filter.mp qr).2.le,(inputs b hb).2.2.2.1⟩
  have retained (i : Base) (hi : i∈J) : (M:ℝ)^(1/5:ℝ)≤(M:ℝ)/i.1 := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    exact (inputs b hb).1
  have fam (i : Base) (_hi : i∈J) (E : Finset (ℕ×ℕ)) (he : E∈F i) :
      E⊆P ∧ E.card≤R ∧ i.2∈E ∧
      (E.prod v)^2≤(M/i.1)*v i.2 ∧ (E.prod v)^3≤(M/i.1)^2 ∧
      Set.InjOn Prod.fst (↑E : Set (ℕ×ℕ)) ∧ 1+σ≤cappedActualLoad M z (i.1*E.prod v) := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp he
    obtain ⟨bt,ki⟩ := mem_filter.mp hb
    subst i
    clear hb
    rename' bt => hb
    obtain ⟨ds,root,load,rank,sq,cube,_,_⟩ := info b hb
    have pool := DS b hb
    have inj := (capped_actual_exact_root_load M b z (D b) price (fun a ha =>
      (mem_cappedActualAtoms M b a).mp ((mem_filter.mp ((mem_filter.mp (ds ha)).1)).1))).1
    exact ⟨pool,rank,root,sq,cube,inj,load.le.trans
      (capped_actual_exact_label_load M U (h b) (D b) z (prof b hb).1
        (smooth b hb) price (fun a ha => prP a (pool ha)) inj)⟩
  have demand : (T.card:ℝ)≤coeff * ∑ i∈J, H i*∑ E∈F i, (1:ℝ)/(E.prod v:ℕ) := by
    apply capped_actual_root_assignment_demand T J F key D H coeff
      (fun b hb => ⟨mem_image_of_mem key hb,mem_image_of_mem D (mem_filter.mpr ⟨hb,rfl⟩)⟩)
    intro i hi E he
    let B := T.filter (fun b => key b=i ∧ D b=E)
    have idat := keyData i hi
    have edat := fam i hi E he
    have vp (a : ℕ×ℕ) (ap : a∈P) : 0<v a := pow_pos (mem_filter.mp (prP a ap).1).2.pos _
    have dp : 0<E.prod v := prod_pos (fun a ha => vp a (edat.1 ha))
    have qpos : 0<v i.2 := vp i.2 idat.2.1
    have qr : v i.2≤E.prod v := Nat.le_of_dvd dp (dvd_prod_of_mem _ edat.2.2.1)
    have rcube : ((E.prod v:ℕ):ℝ)^3≤((M:ℝ)/i.1)^2 := by
      have hh := Nat.div_mul_le_self M i.1
      have hd : ((M/i.1:ℕ):ℝ)≤(M:ℝ)/i.1 := by
        apply (le_div_iff₀ (Nat.cast_pos.mpr idat.1)).mpr
        exact_mod_cast hh
      exact (by exact_mod_cast edat.2.2.2.2.1 :
        ((E.prod v:ℕ):ℝ)^3≤((M/i.1:ℕ):ℝ)^2).trans
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2)
    have length := (scales A range i.1 (E.prod v) (v i.2) idat.1 qpos qr (retained i hi) rcube).2
    have M0 : (0:ℝ)<M := by
      have h := retained i hi
      have mp := Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) M) (1/5)
      by_contra! fake
      have eq : M=0 := by exact_mod_cast (le_antisymm fake (Nat.cast_nonneg (α:=ℝ) M))
      -- Positive source rows exist in each selected fibre.
      obtain ⟨b,bt,_⟩ := mem_image.mp hi
      have bw := mem_Ioc.mp (src bt)
      rw [eq,zero_add] at bw
      omega
    have long : (M:ℝ)^(1/15:ℝ)≤(M:ℝ)/↑(i.1*E.prod v) := by
      simpa only [Real.rpow_def_of_pos M0, div_eq_mul_inv, one_mul] using length
    have fac (b : ℕ) (hb : b∈B) : i.1*E.prod v∣b ∧
        ∃ L⊆Q, L.card≤r ∧ L.prod v=b/(i.1*E.prod v) := by
      obtain ⟨bt,bk,bl⟩ := mem_filter.mp hb
      have z := (info b bt).2.2.2.2.2.2
      rw [bl,show h b=i.1 from congrArg Prod.fst bk] at z
      exact ⟨(mem_filter.mp z.1).2.1,z.2⟩
    have cnt := cof A range B Q i.1 (E.prod v) U r idat.1 dp hu rp long room lo rough (mass A range)
      (fun p pp => ⟨(mem_filter.mp (prQ p pp).1).2,(prQ p pp).2.2⟩)
      ((filter_subset _ _).trans src) fac
    refine cnt.trans_eq ?_
    dsimp [coeff,H]
    rw [Nat.cast_mul,div_mul_eq_div_div]
    ring
  exact capped_actual_aggregate_root_credit M U s T J P F z σ κ (1/4) coeff K
    sp kp (by norm_num) (by dsimp [coeff]; positivity) Kn price prP keyData
    (fun i hi E he => ⟨(fam i hi E he).1,(fam i hi E he).2.2.1,
      (fam i hi E he).2.2.2.2.2.1,(fam i hi E he).2.2.2.2.2.2⟩)
    (fun i hi => second i.1 i.2 (F i) (keyData i hi).1 (keyData i hi).2.1
      (keyData i hi).2.2.1 (retained i hi) (fun E he => ⟨(fam i hi E he).1,(fam i hi E he).2.1,
        (fam i hi E he).2.2.1,(fam i hi E he).2.2.2.1,(fam i hi E he).2.2.2.2.1,
        (fam i hi E he).2.2.2.2.2.1⟩))
    demand

end
end Erdos708
