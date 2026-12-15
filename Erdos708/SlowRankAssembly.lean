import Erdos708.SlowAnchorBanks

namespace Erdos708
open Finset
noncomputable section

/-- §5 (7): actual dyadic-strip count, with anchors selected for every
retained overloaded row and grouped by its unique exact profile and root.
The target load uses the same prime pool without imposing a target rank cap. -/
theorem slow_actual_rank_strip_count (δ A : ℝ) (dp : 0 < δ) (du : δ ≤ 1) (ap : 0 ≤ A) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      ∀ (X θ : ℝ) (s M U m : ℕ) (P T : Finset ℕ)
        (z core : ℕ → ℝ) (profile : ℕ → ℕ),
      0 < X → 1 ≤ Real.log X → 0 < θ →
      reciprocalMass P ≤ A*Real.log X → C*Real.log X ≤ m →
      2 ≤ U → 20 ≤ Real.log (U:ℝ) →
      (∀ q ∈ P, q.Prime ∧ U < q) → (∀ q, 0 ≤ z q) →
      (∀ h, 0 ≤ core h) →
      (∀ v, 0 < v → 0 < profile v ∧ profile v ∣ v ∧
        (∀ p : ℕ, p.Prime → p ∣ profile v → p ∈ primesTo U) ∧
        (∀ p ∈ primesTo U, ¬p ∣ v/profile v)) →
      T ⊆ window 0 M →
      (∀ a ∈ T, let S := P.filter (· ∣ a/profile a)
        core (profile a) < 1 ∧ m ≤ S.card ∧ S.card < 2*m ∧
        2+δ < core (profile a)+S.sum z ∧
        (θ*S.card ≤ δ/64 ∨ ∀ q ∈ S, θ ≤ z q)) →
      let I := (window s M).filter (fun b => core (profile b) < 1)
      let Z := fun b => core (profile b)+(P.filter (· ∣ b)).sum z
      (δ/4/(1+δ/4))*(X^12/K)*θ*(T.card:ℝ) ≤
        ∑ b ∈ I, max (Z b-1) 0 := by
  classical
  obtain ⟨C,cp,cut⟩ := slow_rank_strip_actual_anchor δ A dp du ap 4200
  obtain ⟨K,kp,pay⟩ := slow_anchor_strip_payment
  refine ⟨C,K,cp,kp,?_⟩
  intro X θ s M U m P T z core profile xp xl tp mass cm hu ul pr zn cn prof src over I Z
  let k := ⌊δ/64*m/2⌋₊
  let G := U^4200
  let N := fun h : ℕ => M/h/G
  have reserve : Real.exp (4200*Real.log (U:ℝ)) ≤ G := by
    dsimp [G]
    rw [show (4200:ℝ) = ((4200:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log (by positivity)]
    norm_cast
  have pos (a : ℕ) (ha : a ∈ T) : 0 < a := (mem_Ioc.mp (src ha)).1
  have witness (a : ℕ) (ha : a ∈ T) : ∃ D : Finset ℕ, ∃ p : ℕ,
      D ⊆ P ∧ D.card ≤ 2*m ∧ p ∈ D ∧ θ ≤ z p ∧
      1+δ/4 < core (profile a)+D.sum z ∧
      profile a*D.prod id ∣ a ∧ k+1 ≤ (P.filter (· ∣ a/(profile a*D.prod id))).card ∧
      (D.prod id)^2 ≤ N (profile a)*p ∧ profile a*G*N (profile a) ≤ M ∧
      (2:ℝ)^(2*m)*Real.exp (reciprocalMass P)*X^12*(reciprocalMass P)^k ≤ k.factorial := by
    obtain ⟨hp,hd,_,_⟩ := prof a (pos a ha)
    obtain ⟨su,ms,sm,ov,test⟩ := over a ha
    obtain ⟨gain,capacity,D,ds,ne,dc,sat,ad,rank,root⟩ :=
      cut X θ (core (profile a)) M a (profile a) m U P z xp xl mass cm hu hp
        (src ha) hd pr (fun q _ => zn q) (cn _) su tp.le ms sm ov test
    obtain ⟨p,hp⟩ := ne
    exact ⟨D,p,ds.trans (filter_subset _ _),dc.le,hp,(root p hp).1,sat,ad,rank,
      (root p hp).2,capacity,gain⟩
  by_cases nt : T.Nonempty
  · obtain ⟨a,ha⟩ := nt
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,gain⟩ := witness a ha
    let anchor := fun a : ℕ => if ha : a ∈ T then Classical.choose (witness a ha) else ∅
    let root := fun a : ℕ => if ha : a ∈ T then
      Classical.choose (Classical.choose_spec (witness a ha)) else 0
    have data (a : ℕ) (ha : a ∈ T) :
        anchor a ⊆ P ∧ (anchor a).card ≤ 2*m ∧ root a ∈ anchor a ∧ θ ≤ z (root a) ∧
        1+δ/4 < core (profile a)+(anchor a).sum z ∧
        profile a*(anchor a).prod id ∣ a ∧
        k+1 ≤ (P.filter (· ∣ a/(profile a*(anchor a).prod id))).card ∧
        ((anchor a).prod id)^2 ≤ N (profile a)*root a ∧
        profile a*G*N (profile a) ≤ M := by
      have e := Classical.choose_spec (Classical.choose_spec (witness a ha))
      simpa only [anchor,root,dif_pos ha] using
        (show _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ from
          ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2.1,e.2.2.2.2.2.1,
            e.2.2.2.2.2.2.1,e.2.2.2.2.2.2.2.1,e.2.2.2.2.2.2.2.2.1⟩)
    let key := fun a : ℕ => (profile a,root a)
    let F := T.image key
    let R := fun e => T.filter (fun a => key a=e)
    let D := fun e => (R e).image anchor
    let cells := fun e d => (R e).filter (fun a => anchor a=d)
    let Q := fun v : ℕ => P.filter (· ∣ v)
    have groups (e : ℕ×ℕ) (he : e ∈ F) :
        0 < e.1 ∧ 0 < e.2 ∧ e.1*G*N e.1 ≤ M ∧ θ ≤ z e.2 := by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      have d := data a ha
      exact ⟨(prof a (pos a ha)).1,(pr _ (d.1 d.2.2.1)).1.pos,
        d.2.2.2.2.2.2.2.2,d.2.2.2.1⟩
    have fam (e : ℕ×ℕ) (he : e ∈ F) (d : Finset ℕ) (hd : d ∈ D e) :
        d ⊆ P ∧ d.card ≤ 2*m ∧ e.2 ∈ d ∧ (d.prod id)^2 ≤ N e.1*e.2 := by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
      obtain ⟨at',eq⟩ := mem_filter.mp ha
      rw [← eq]
      have h := data a at'
      exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.2.2.2.1⟩
    have cover (e : ℕ×ℕ) (he : e ∈ F) : R e ⊆ (D e).biUnion (cells e) := by
      intro a ha
      exact mem_biUnion.mpr ⟨anchor a,mem_image.mpr ⟨a,ha,rfl⟩,mem_filter.mpr ⟨ha,rfl⟩⟩
    have assigned (e : ℕ×ℕ) (he : e ∈ F) (d : Finset ℕ) (hd : d ∈ D e)
        (a : ℕ) (ha : a ∈ cells e d) :
        a ∈ window 0 M ∧ e.1*d.prod id ∣ a ∧
        (∀ q ∈ primesTo U, ¬q ∣ a/e.1) ∧
        k+1 ≤ (P.filter (· ∣ a/(e.1*d.prod id))).card := by
      obtain ⟨ha,eqd⟩ := mem_filter.mp ha
      obtain ⟨at',eqe⟩ := mem_filter.mp ha
      rw [← eqe,← eqd]
      have d := data a at'
      exact ⟨src at',d.2.2.2.2.2.1,(prof a (pos a at')).2.2.2,d.2.2.2.2.2.2.1⟩
    have bank (e : ℕ×ℕ) (he : e ∈ F) (d : Finset ℕ) (hd : d ∈ D e)
        (v : ℕ) (hv : v ∈ window s M) (vd : e.1*d.prod id ∣ v)
        (clean : ∀ q ∈ primesTo U, ¬q ∣ v/e.1) :
        v ∈ I ∧ profile v=e.1 ∧ e.2 ∈ Q v ∧ 1+δ/4 ≤ Z v := by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
      obtain ⟨at',eqe⟩ := mem_filter.mp ha
      rw [← eqe] at vd clean ⊢
      have av := data a at'
      have vp : 0 < v := (Nat.zero_le s).trans_lt (mem_Ioc.mp hv).1
      have div : profile a ∣ v := (dvd_mul_right _ _).trans vd
      obtain ⟨h,hprop,unique⟩ := slow_exact_profile_partition U v vp
      have eq : profile v=profile a :=
        (unique _ (prof v vp)).trans (unique _
          ⟨(prof a (pos a at')).1,div,(prof a (pos a at')).2.2.1,clean⟩).symm
      have incl : anchor a ⊆ Q v := by
        intro q hq
        exact mem_filter.mpr ⟨av.1 hq,
          (dvd_prod_of_mem id hq).trans ((dvd_mul_left _ _).trans vd)⟩
      have le : (anchor a).sum z ≤ (Q v).sum z :=
        sum_le_sum_of_subset_of_nonneg incl (fun q _ _ => zn q)
      refine ⟨mem_filter.mpr ⟨hv,?_⟩,eq,incl av.2.2.1,?_⟩
      · rw [eq]
        exact (over a at').1
      · change 1+δ/4 ≤ core (profile v)+(Q v).sum z
        rw [eq]
        linarith only [av.2.2.2.2.1,le]
    have paid := pay s M U G (2*m) k X (δ/4) θ P I F D R cells N profile Q z Z hu ul
      reserve xp (by positivity) tp pr groups fam cover assigned gain zn
      (fun v _ => le_add_of_nonneg_left (cn (profile v))) bank
    have all : T ⊆ F.biUnion R := by
      intro a ha
      exact mem_biUnion.mpr ⟨key a,mem_image.mpr ⟨a,ha,rfl⟩,mem_filter.mpr ⟨ha,rfl⟩⟩
    have card : (T.card:ℝ) ≤ ∑ e ∈ F, ((R e).card:ℝ) := by
      exact_mod_cast (card_le_card all).trans (Finset.card_biUnion_le (s := F) (t := R))
    exact (mul_le_mul_of_nonneg_left card (by positivity)).trans paid
  · rw [not_nonempty_iff_eq_empty.mp nt]
    simp only [card_empty,Nat.cast_zero,mul_zero]
    exact sum_nonneg fun _ _ => le_max_right _ _

end
end Erdos708
