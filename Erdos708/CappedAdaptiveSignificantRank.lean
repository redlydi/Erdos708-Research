import Erdos708.CappedActualHighRankStrip
import Erdos708.CappedAdaptiveUnsaturatedOrder
import Erdos708.CappedActualExternalPool

namespace Erdos708
open Finset Filter
/-- Fixed-strip transfer for a chosen subset of the actual exterior atoms. -/
theorem capped_actual_subrank_strip_credit :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*Real.log (M:ℝ) →
      (Real.log (Real.log (Real.log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let U := cappedAdaptiveU M A
      ∀ (s R k j : ℕ) (T : Finset ℕ) (P Q : Finset (ℕ × ℕ))
        (z : ℕ → ℝ) (δ θ : ℝ) (S : ℕ → Finset (ℕ × ℕ)),
      0 < δ → δ ≤ 1 → 0 < θ → 4200 ≤ k → j < k →
      (∀ p ∈ primesTo M, 0 ≤ z p) →
      (∀ a ∈ P, a.1 ∈ primesTo M ∧ U < a.1 ∧ 0 < a.2) →
      T ⊆ window 0 M →
      (∀ b ∈ T, S b ⊆ cappedActualExternalAtoms M U b) →
      (∀ b ∈ T,
        let S := S b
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
  intro A range lower U s R k j T P Q z δ θ S dp du tp depth extra price pr source subset inputs C μ σ
  obtain ⟨hu,_,_,_,_,_,_⟩ := geometry A range lower (cappedAdaptivePZero M A) le_rfl
  have up : 0 < U := by omega
  let h := slowActualProfile U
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
    have sa : S b ⊆ cappedActualAtoms M b := (subset b hb).trans (filter_subset _ _)
    have out (a : ℕ × ℕ) (ha : a ∈ S b) : U < a.1 ∧ ¬a.1 ∣ h b := by
      have gt := (mem_filter.mp (subset b hb ha)).2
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
      (mem_cappedActualAtoms M b a).mp ((mem_filter.mp (subset b hb (ds ha))).1))).1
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


/-- §7 significant-rank numerical exclusion for an actual selected exterior
subset whose atoms all have price at least the root threshold. -/
theorem capped_actual_subrank_dyadic_factorial (δ Mass W Hc : ℝ)
    (dp : 0 < δ) (du : δ ≤ 1) (mn : 0 ≤ Mass) (wp : 0 < W) (hn : 0 < Hc) :
    ∃ Cut K : ℝ, 0 < Cut ∧ 0 < K ∧
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*Real.log (M:ℝ) →
      (Real.log (Real.log (Real.log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let U := cappedAdaptiveU M A
      ∀ (s : ℕ) (T : Finset ℕ) (P : Finset (ℕ × ℕ)) (z : ℕ → ℝ)
        (S : ℕ → Finset (ℕ × ℕ)) (X θ : ℝ),
      0 < X → 1 ≤ Real.log X → 1/X^2 ≤ θ →
      (∀ a ∈ P, a.1 ∈ primesTo M ∧ U < a.1 ∧ 0 < a.2) →
      (∑ e ∈ P, 1/(cappedActualAtomValue e:ℝ)) ≤ Mass*Real.log X →
      (∀ p ∈ primesTo M, 0 ≤ z p) → T ⊆ window 0 M →
      (∀ b ∈ T, S b ⊆ cappedActualExternalAtoms M U b ∧ S b ⊆ P ∧
        Cut*Real.log X ≤ (S b).card ∧ (S b).card ≤ W*X ∧
        cappedActualLoad M z (slowActualProfile U b) < 1 ∧
        2+δ < cappedActualLoad M z (slowActualProfile U b)+(S b).sum (cappedActualAtomPrice z) ∧
        (∀ a ∈ S b, θ ≤ cappedActualAtomPrice z a) ∧
        cappedActualLoad M z b ≤ W*X) →
      (∑ b ∈ (window s M).filter (fun b => cappedActualLoad M z (slowActualProfile U b) < 1),
          max (cappedActualLoad M z b-1) 0) ≤ Hc*(A.card:ℝ)*X →
      (∑ b ∈ T, cappedActualLoad M z b) ≤ K*(A.card:ℝ)/X^7 := by
  classical
  let η := δ/64
  have ep : 0 < η := by positivity
  obtain ⟨Cut0,cp,cut⟩ := slow_rank_cutoff η Mass ep mn
  let F := max Cut0 (4200/η)
  have Fp : 0 < F := cp.trans_le (le_max_left _ _)
  let C := 72*Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
  let σ := δ/4
  have σp : 0 < σ := by positivity
  let G := C*C/(1/4:ℝ)^2*((1+σ)/σ)
  have Gp : 0 < G := by positivity
  let K := G*Hc*W*(W+1)
  refine ⟨2*F,K,by positivity,by positivity,?_⟩
  filter_upwards [capped_actual_subrank_strip_credit] with M transfer
  intro A scale fine U s T P z S X θ Xp large θlo pool mass price src rows hinge
  let μ := ∑ e ∈ P, 1/(cappedActualAtomValue e:ℝ)
  let rank (b : ℕ) := (S b).card
  let idx (b : ℕ) := Nat.log 2 (rank b)
  let R := ⌊W*X⌋₊
  let I := (Finset.range (R+1)).filter (fun i => F*Real.log X ≤ ((2^i:ℕ):ℝ))
  have X1 : 1 ≤ X := by linarith [Real.log_le_sub_one_of_pos Xp]
  have θp : 0 < θ := (by positivity : 0 < 1/X^2).trans_le θlo
  have μn : 0 ≤ μ := sum_nonneg (fun _ _ => by positivity)
  have H0 : 0 ≤ ∑ b ∈ (window s M).filter (fun b => cappedActualLoad M z (slowActualProfile U b) < 1),
      max (cappedActualLoad M z b-1) 0 := sum_nonneg (fun _ _ => le_max_right _ _)
  have rank_pos (b : ℕ) (hb : b ∈ T) : 0 < rank b := by
    have low : 0 < 2*F*Real.log X := by positivity
    exact_mod_cast low.trans_le (rows b hb).2.2.1
  have lo (b : ℕ) (hb : b ∈ T) : 2^idx b ≤ rank b := Nat.pow_log_le_self 2 (rank_pos b hb).ne'
  have hi (b : ℕ) : rank b < 2*2^idx b := by
    simpa only [idx,pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (rank b)
  have maps (b : ℕ) (hb : b ∈ T) : idx b ∈ I := by
    have ub : rank b ≤ R := Nat.le_floor (rows b hb).2.2.2.1
    have idxle : idx b ≤ rank b := Nat.log_le_self _ _
    have hiR : (rank b:ℝ) < 2*((2^idx b:ℕ):ℝ) := by exact_mod_cast hi b
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (idxle.trans ub)),
      by linarith [(rows b hb).2.2.1]⟩
  have fiber (i : ℕ) (hiI : i ∈ I) :
      ∑ b ∈ T.filter (fun b => idx b = i), cappedActualLoad M z b ≤ G*Hc*W*(A.card:ℝ)/X^8 := by
    let T' := T.filter (fun b => idx b = i)
    let m : ℕ := 2^i
    let k := ⌊η*m⌋₊
    let j := ⌊η*m/2⌋₊
    have Fm : F*Real.log X ≤ m := (mem_filter.mp hiI).2
    have cm : Cut0*Real.log X ≤ m :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans Fm
    obtain ⟨jk,_,gain⟩ := cut X μ m Xp large μn mass cm
    have big : (4200:ℝ) ≤ η*m := by
      have low : 4200/η ≤ (m:ℝ) :=
        (le_max_right Cut0 _).trans ((le_mul_of_one_le_right Fp.le large).trans Fm)
      exact ((div_le_iff₀ ep).mp low).trans_eq (mul_comm _ _)
    have kDepth : 4200 ≤ k := Nat.le_floor (by norm_num; exact big)
    have estimate := transfer A scale fine s (2*m) k j T' P P z δ θ S dp du θp kDepth
      (by omega) price pool ((filter_subset _ _).trans src)
      (fun b hb => (rows b (mem_filter.mp hb).1).1) (by
        intro b hb
        obtain ⟨bt,bi⟩ := mem_filter.mp hb
        have rm := lo b bt
        have rM := hi b
        rw [bi] at rm rM
        obtain ⟨_,sp,_,_,unsat,over,high,_⟩ := rows b bt
        refine ⟨sp,fun a ha _ => sp ha,rM.le,unsat,over,?_,?_⟩
        · exact (Nat.floor_le (by positivity : 0 ≤ η*m)).trans
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr rm) ep.le)
        · intro D ds
          have em : (D.filter (fun a => cappedActualAtomPrice z a < θ)) = ∅ := by
            apply not_nonempty_iff_eq_empty.mp
            rintro ⟨a,ha⟩
            exact (not_lt_of_ge (high a (ds (mem_filter.mp ha).1))) (mem_filter.mp ha).2
          rw [em,sum_empty]
          positivity)
    have gain' : ((2:ℝ)^(2*m)*Real.exp μ)*(μ^j/(j.factorial:ℝ)) ≤ 1/X^12 := by
      have fp : (0:ℝ) < j.factorial := by positivity
      apply (le_div_iff₀ (by positivity : 0 < X^12)).mpr
      calc
        _ = (((2:ℝ)^(2*m)*Real.exp μ*X^12*μ^j)/(j.factorial:ℝ)) := by ring
        _ ≤ _ := (div_le_iff₀ fp).mpr (by simpa using gain)
    have inv : 1/θ ≤ X^2 := by
      apply (div_le_iff₀ θp).mpr
      simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < X^2)).mp θlo
    have card : (T'.card:ℝ) ≤ G*Hc*(A.card:ℝ)/X^9 := by
      refine estimate.trans ?_
      let HH := ∑ b ∈ (window s M).filter (fun b => cappedActualLoad M z (slowActualProfile U b) < 1),
        max (cappedActualLoad M z b-1) 0
      change ((C*(μ^j/(j.factorial:ℝ)))*
        (C*(2:ℝ)^(2*m)*Real.exp μ/(1/4:ℝ)^2)*((1+σ)/σ)/θ)*HH ≤ _
      calc
        _ = G*(1/θ)*(((2:ℝ)^(2*m)*Real.exp μ)*(μ^j/(j.factorial:ℝ)))*HH := by dsimp [G]; ring
        _ ≤ G*(X^2)*(1/X^12)*(Hc*(A.card:ℝ)*X) := by
          apply mul_le_mul _ hinge H0 (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left inv Gp.le) gain' (by positivity) (by positivity)
        _ = _ := by field_simp [Xp.ne']; ring
    calc
      _ ≤ ∑ _b ∈ T', W*X := sum_le_sum (fun b hb => (rows b (mem_filter.mp hb).1).2.2.2.2.2.2.2)
      _ = (T'.card:ℝ)*(W*X) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (G*Hc*(A.card:ℝ)/X^9)*(W*X) := mul_le_mul_of_nonneg_right card (by positivity)
      _ = _ := by field_simp [Xp.ne']; ring
  have count : (I.card:ℝ) ≤ (W+1)*X := by
    have cl : (I.card:ℝ) ≤ (R:ℝ)+1 := by
      exact_mod_cast (card_le_card (filter_subset _ _ : I ⊆ Finset.range (R+1))).trans_eq (card_range _)
    have fl : (R:ℝ) ≤ W*X := Nat.floor_le (by positivity)
    calc
      _ ≤ W*X+1 := cl.trans (add_le_add_right fl _)
      _ ≤ W*X+X := add_le_add_left X1 _
      _ = _ := by ring
  rw [← sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ _i ∈ I, G*Hc*W*(A.card:ℝ)/X^8 := sum_le_sum fiber
    _ = (I.card:ℝ)*(G*Hc*W*(A.card:ℝ)/X^8) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ((W+1)*X)*(G*Hc*W*(A.card:ℝ)/X^8) := mul_le_mul_of_nonneg_right count (by positivity)
    _ = _ := by dsimp [K]; field_simp [Xp.ne']; ring
/-- §7 second pruning: among the actual unsaturated overloaded source rows
remaining below the previous full-rank cutoff, those of significant rank
above a constant times log ell have negligible full source price. -/
theorem capped_actual_adaptive_significant_rank_exclusion
    (δ ε Full : ℝ) (dp : 0 < δ) (du : δ ≤ 1) (ep : 0 < ε) (fp : 0 < Full) :
    ∃ Speed Cut : ℝ, 1 ≤ Speed ∧ 0 < Cut ∧
    ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (A : Finset ℕ) (z : ℕ → ℝ),
      A ⊆ window 0 M → A.Nonempty →
      (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) →
      0 ≤ objective A (window s M) (cappedActualLoad M z) →
      cappedAdaptiveT M A ≤ (3/10:ℝ)*Real.log (M:ℝ) →
      Speed^2*(Real.log (Real.log (Real.log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let U := cappedAdaptiveU M A
      let X := cappedAdaptiveEll M A
      let θ := cappedAdaptiveKappa M A
      ∀ T : Finset ℕ, T ⊆ A →
      (∀ b ∈ T,
        (cappedActualExternalAtoms M U b).card ≤ Full*X ∧
        cappedActualLoad M z (slowActualProfile U b) < 1 ∧
        2+δ < cappedActualLoad M z b ∧
        Cut*Real.log X ≤ (cappedActualSignificantAtoms M U b θ z).card) →
      (∑ b ∈ T, cappedActualLoad M z b) ≤ ε*(A.card:ℝ) := by
  obtain ⟨HC,hcp,hinges⟩ := capped_actual_adaptive_unsaturated_order
  let MC := Real.log 8+10/Real.log 2+4
  have MCp : 0 ≤ MC := by
    have := Real.log_pos (by norm_num : (1:ℝ)<8)
    have := Real.log_pos (by norm_num : (1:ℝ)<2)
    dsimp [MC]
    positivity
  obtain ⟨Cut,K,cp,kp,ex⟩ := capped_actual_subrank_dyadic_factorial (δ/2) MC (Full+1) HC
    (by positivity) (by linarith) MCp (by positivity) hcp
  let Speed := max 60 (2*Full/δ)
  have Speed60 : 60 ≤ Speed := le_max_left _ _
  have Speed1 : 1 ≤ Speed := (by norm_num : (1:ℝ) ≤ 60).trans Speed60
  have Speedp : 0 < Speed := zero_lt_one.trans_le Speed1
  refine ⟨Speed,Cut,Speed1,cp,?_⟩
  have Lt : Tendsto (fun M : ℕ => Real.log (M:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have Dt := Real.tendsto_log_atTop.comp Lt
  have Et := Real.tendsto_log_atTop.comp Dt
  filter_upwards [eventually_ge_atTop (2:ℕ),Dt.eventually_ge_atTop (1:ℝ),
    Et.eventually_ge_atTop (max (Real.exp 1) (K/ε)), ex, hinges,
    capped_actual_adaptive_V_budget 1 zero_lt_one, capped_actual_adaptive_significant_pool_mass,
    capped_actual_adaptive_lower_scales Speed Speed1] with M hm d1 grows prune hinge vol pm scales
  intro s A z src ne price good scale lower U X θ T ts rows
  let P := cappedSourceSignificantPool M U θ z
  let S b := cappedActualSignificantAtoms M U b θ z
  have lower60 : (60:ℝ)^2*(Real.log (Real.log (Real.log (M:ℝ))))^2 ≤ cappedAdaptiveT M A :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) Speed60 _) (by positivity)).trans lower
  have lower1 : (Real.log (Real.log (Real.log (M:ℝ))))^2 ≤ cappedAdaptiveT M A := by
    have sqle := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) Speed1 2
    apply le_trans _ lower
    simpa only [one_pow,one_mul] using
      mul_le_mul_of_nonneg_right sqle (sq_nonneg (Real.log (Real.log (Real.log (M:ℝ)))))
  have Db : Real.log (Real.log (M:ℝ)) ≤ cappedAdaptiveB M A := le_max_right _ _
  have eX : max (Real.exp 1) (K/ε) ≤ X :=
    grows.trans (Real.log_le_log (zero_lt_one.trans_le d1) Db)
  have eb : Real.exp 1 ≤ X := (le_max_left _ _).trans eX
  have xp : 0 < X := (Real.exp_pos _).trans_le eb
  have x1 : 1 ≤ X := by linarith [Real.add_one_le_exp 1]
  have logx : 1 ≤ Real.log X := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) eb
  have fB := scales A lower
  have θlo : 1/X^2 ≤ θ := fB.2.1
  have θp : 0 < θ := (by positivity : 0 < 1/X^2).trans_le θlo
  have small : θ*(Full*X) ≤ δ/2 := by
    change 1/(X*cappedAdaptiveF M A)*(Full*X) ≤ _
    have fps := Speedp.trans_le fB.1
    rw [show 1/(X*cappedAdaptiveF M A)*(Full*X) = Full/cappedAdaptiveF M A by
      field_simp [xp.ne',fps.ne']; ring]
    apply (div_le_iff₀ fps).mpr
    have h := (le_max_right 60 (2*Full/δ)).trans fB.1
    have h := (div_le_iff₀ dp).mp h
    linarith
  have mr : (0:ℝ) < M := Nat.cast_pos.mpr (by omega)
  have lp : 0 < Real.log (M:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < M by omega))
  have Vle : cappedAdaptiveV M A ≤ Real.log (M:ℝ) := (div_le_one lp).mp (vol A scale)
  have um : U ≤ M := by
    have le : (U:ℝ) ≤ Real.exp (Real.log (M:ℝ)) :=
      (Nat.floor_le (Real.exp_pos (cappedAdaptiveV M A)).le).trans (Real.exp_le_exp.mpr Vle)
    rw [Real.exp_log mr] at le
    exact_mod_cast le
  have price0 (p : ℕ) (hp : p ∈ primesTo M) := (price p hp).1
  have Pinfo (a : ℕ × ℕ) (ha : a ∈ P) : a.1 ∈ primesTo M ∧ U < a.1 ∧ 0 < a.2 := by
    have i := (capped_source_external_pool_mem M U a).mp (mem_filter.mp ha).1
    exact ⟨i.1,i.2.1,i.2.2.1⟩
  have mass : (∑ e ∈ P, 1/(cappedActualAtomValue e:ℝ)) ≤ MC*Real.log X := by
    have h := pm s A z src ne price good scale lower60
    change (∑ e ∈ P, 1/(cappedActualAtomValue e:ℝ)) ≤ _ at h
    refine h.trans ?_
    have nn : 0 ≤ Real.log 8+10/Real.log 2+2 := by
      have := Real.log_pos (by norm_num : (1:ℝ)<8)
      have := Real.log_pos (by norm_num : (1:ℝ)<2)
      positivity
    have mul := le_mul_of_one_le_right nn logx
    dsimp [MC]
    linarith [add_mul (Real.log 8+10/Real.log 2+2) 2 (Real.log X)]
  have out := prune A scale lower1 s T P z S X θ xp logx θlo Pinfo mass price0 (ts.trans src)
    (by
      intro b bt
      obtain ⟨rk,uns,over,high⟩ := rows b bt
      have bw := src (ts bt)
      have bp := (mem_Ioc.mp bw).1
      have ext : S b ⊆ cappedActualExternalAtoms M U b := filter_subset _ _
      have sP : S b ⊆ P := fun e he => mem_filter.mpr
        ⟨capped_actual_external_atoms_subset_pool M U b bw (ext he),(mem_filter.mp he).2⟩
      have rank : ((S b).card:ℝ) ≤ Full*X := (Nat.cast_le.mpr (card_le_card ext)).trans rk
      have xtra : Full*X ≤ (Full+1)*X := by nlinarith
      obtain ⟨_,divs,_,clean⟩ := slowActualProfile_spec U b bp
      have eqsmall : (cappedActualSmallAtoms M U b).sum (cappedActualAtomPrice z) =
          cappedActualLoad M z (slowActualProfile U b) := by
        rw [capped_actual_profile_small_load M U b _ z um bp divs clean,
          capped_actual_profile_eq_smooth U b bp]
        exact (capped_actual_smooth_profile_load_equal M U b um z).symm
      have loss := capped_actual_insignificant_loss M U b θ z θp.le
      rw [eqsmall] at loss
      have sm := (mul_le_mul_of_nonneg_left rk θp.le).trans small
      have full : cappedActualLoad M z b ≤ (Full+1)*X := by
        have sp := capped_actual_small_external_load M U b z
        rw [eqsmall] at sp
        have sumw : (cappedActualExternalAtoms M U b).sum (cappedActualAtomPrice z) ≤
            ((cappedActualExternalAtoms M U b).card:ℝ) :=
          (sum_le_sum (fun e _ => min_le_right _ (1:ℝ))).trans_eq (by simp)
        nlinarith only [sp,sumw,rk,uns,x1]
      exact ⟨ext,sP,high,rank.trans xtra,uns,by linarith only [over,loss,sm],
        (fun e he => (mem_filter.mp he).2.le),full⟩)
    (hinge s A z src ne price good scale lower1)
  have kx : K/ε ≤ X := (le_max_right _ _).trans eX
  have ek : K/X ≤ ε := (div_le_iff₀ xp).mpr
    (by simpa only [mul_comm] using (div_le_iff₀ ep).mp kx)
  have pow : X ≤ X^7 := by
    simpa only [pow_one] using (pow_le_pow_right₀ x1 (by decide : 1 ≤ 7))
  calc
    _ ≤ K*(A.card:ℝ)/X^7 := out
    _ = (K/X^7)*(A.card:ℝ) := by ring
    _ ≤ (K/X)*(A.card:ℝ) := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left kp.le xp pow) (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right ek (Nat.cast_nonneg _)


end Erdos708
