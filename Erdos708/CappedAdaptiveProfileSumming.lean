import Erdos708.CappedActualAssembly
import Erdos708.CappedActualProfileBridge

namespace Erdos708
open Finset
noncomputable section

/-- §9: the three class charges add to one actual source-profile
charge against the original unsaturated target hinge. -/
theorem capped_actual_profile_three_charges
    (A : Finset ℕ) (s M U h : ℕ) (κ ε : ℝ)
    (z : ℕ→ℝ) (E : Finset ℕ) (um : U≤M) (hp : 0<h)
    (smooth : ∀ p : ℕ, p.Prime → p∣h → p≤U)
    (price : ∀ p∈primesTo M, 0≤z p) :
    let T := Real.exp (Real.log ((M:ℝ)/h)/3)
    let c := cappedActualLoad U z h
    let I := (window s M).filter (fun b => cappedAdaptiveSmoothPart U b=h)
    let Sg b := cappedActualSignificantAtoms M U b κ z
    let B b := cappedAssemblyLargeRareAtoms M U b κ T z E
    let Y b := c+(Sg b).sum (cappedActualAtomPrice z)
    let Y₀ b := c+((Sg b)\(B b)).sum (cappedActualAtomPrice z)
    let expanded b := c+cappedAssemblyRarePrice z (cappedAssemblyFirstRare M U b κ T z E)
    let L := A.filter (fun a => (B a).Nonempty)
    let F := (A\L).filter (fun a => 1≤expanded a)
    let G := (A\L).filter (fun a => expanded a<1)
    (∑ b∈L,max (Y b-2) 0)≤(∑ b∈I,(max (Y b-1) 0-max (Y₀ b-1) 0))+ε*(L.card:ℝ) →
    (∑ b∈F,max (Y b-2) 0)≤(∑ b∈I.filter (fun b => 1≤expanded b),max (Y₀ b-1) 0)+ε*(F.card:ℝ) →
    (∑ b∈G,max (Y b-2) 0)≤(∑ b∈I.filter (fun b => expanded b<1),max (Y₀ b-1) 0)+ε*(G.card:ℝ) →
    (∑ b∈A,max (Y b-2) 0)≤(∑ b∈I,max (cappedActualLoad M z b-1) 0)+ε*(A.card:ℝ) := by
  classical
  intro T c I Sg B Y Y₀ expanded L F G pL pF pG
  obtain ⟨cover,lf,lg,fg,q⟩ := capped_actual_three_source_classes A M U h κ z E
  change A=L∪F∪G at cover
  change Disjoint L F at lf
  change Disjoint L G at lg
  change Disjoint F G at fg
  change (∑ a∈A,max (Y a-2) 0)=(∑ a∈L,max (Y a-2) 0)+
    (∑ a∈F,max (Y a-2) 0)+(∑ a∈G,max (Y a-2) 0) at q
  have ds : Disjoint (L∪F) G := by exact disjoint_sup_left.mpr ⟨lg,fg⟩
  have card : (A.card:ℝ)=(L.card:ℝ)+F.card+G.card := by
    exact_mod_cast (show A.card=L.card+F.card+G.card by rw [cover,card_union_of_disjoint ds,card_union_of_disjoint lf])
  let J := (window s M).filter (fun b => h∣b ∧ ∀ p∈primesTo U, ¬p∣b/h)
  have eql : J=I := by
    unfold I
    rw [← capped_saturated_smooth_bank_eq s M U h hp smooth]
    ext b
    constructor
    · intro hb
      obtain ⟨win,hd,clean⟩ := mem_filter.mp hb
      have cp : h.Coprime (b/h) := by
        apply Nat.coprime_of_dvd
        intro p pp ph
        exact clean p (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (smooth p pp ph)),pp⟩)
      exact mem_filter.mpr ⟨win,hd,cp,clean⟩
    · intro hb
      obtain ⟨win,hd,_,clean⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨win,hd,clean⟩
  have res := (capped_actual_three_target_resources s M U h κ z E um price).1
  change (∑ b∈J,max (Y b-1) 0)=
    (∑ b∈J,(max (Y b-1) 0-max (Y₀ b-1) 0))+
    (∑ b∈J.filter (fun b => 1≤expanded b),max (Y₀ b-1) 0)+
    (∑ b∈J.filter (fun b => expanded b<1),max (Y₀ b-1) 0) at res
  rw [eql] at res
  have pay : (∑ b∈I,max (Y b-1) 0) ≤ ∑ b∈I,max (cappedActualLoad M z b-1) 0 := by
    apply sum_le_sum
    intro b hb
    have rb : b∈J := eql.symm ▸ hb
    obtain ⟨win,hd,cl⟩ := mem_filter.mp rb
    have bp := (Nat.zero_le s).trans_lt (mem_Ioc.mp win).1
    have core := capped_actual_profile_small_load M U b h z um bp hd cl
    have p := (capped_actual_significant_load_le M U b κ z price).2
    rw [core] at p
    exact p
  have combined := add_le_add (add_le_add pL pF) pG
  rw [← q] at combined
  refine combined.trans ?_
  calc
    _ = (∑ b∈I,max (Y b-1) 0)+ε*(A.card:ℝ) := by
      rw [res,card]
      ring
    _ ≤ _ := add_le_add_right pay _

/-- §9: sum completed h-profile charges without reusing any target
row. The target bank is restricted to the original unsaturated labels. -/
theorem capped_actual_sum_profile_charges
    (A : Finset ℕ) (s M U : ℕ) (κ ε : ℝ) (z : ℕ→ℝ) (um : U≤M)
    (unsat : ∀ b∈A, cappedActualLoad U z (cappedAdaptiveSmoothPart U b)<1)
    (paid : ∀ h∈A.image (cappedAdaptiveSmoothPart U),
      let I := (window s M).filter (fun b => cappedAdaptiveSmoothPart U b=h)
      let Aₕ := A.filter (fun b => cappedAdaptiveSmoothPart U b=h)
      let Y b := cappedActualLoad U z h+
        (cappedActualSignificantAtoms M U b κ z).sum (cappedActualAtomPrice z)
      (∑ b∈Aₕ,max (Y b-2) 0)≤
        (∑ b∈I,max (cappedActualLoad M z b-1) 0)+ε*(Aₕ.card:ℝ)) :
    let Y b := cappedActualLoad U z (cappedAdaptiveSmoothPart U b)+
      (cappedActualSignificantAtoms M U b κ z).sum (cappedActualAtomPrice z)
    let J := (window s M).filter (fun b => cappedActualLoad U z (cappedAdaptiveSmoothPart U b)<1)
    (∑ b∈A,max (Y b-2) 0)≤
      (∑ b∈J,max (cappedActualLoad M z b-1) 0)+ε*(A.card:ℝ) := by
  classical
  intro Y J
  let f := cappedAdaptiveSmoothPart U
  let H := A.image f
  let F h := A.filter (fun b => f b=h)
  let g b := max (cappedActualLoad M z b-1) 0
  let T := (window s M).filter (fun b => f b∈H)
  have sourceEq : (∑ b∈A,max (Y b-2) 0)=∑ h∈H,∑ b∈F h,max (Y b-2) 0 :=
    (sum_fiberwise_of_maps_to (fun _ hb => mem_image_of_mem f hb) _).symm
  have targetEq : (∑ b∈T,g b)=∑ h∈H,∑ b∈(window s M).filter (fun b => f b=h),g b := by
    rw [← sum_fiberwise_of_maps_to (s:=T) (t:=H) (fun b hb => (mem_filter.mp hb).2)]
    apply sum_congr rfl
    intro h hh
    congr 1
    ext b
    simp only [T,mem_filter]
    constructor
    · rintro ⟨⟨w,_⟩,eq⟩
      exact ⟨w,eq⟩
    · rintro ⟨w,eq⟩
      exact ⟨⟨w,eq.symm ▸ hh⟩,eq⟩
  have cc : (∑ h∈H, (F h).card:ℝ)=A.card := calc
    _ = ∑ h∈H,∑ _b∈F h, (1:ℝ) := sum_congr rfl (fun _ _ => by simp)
    _ = ∑ _b∈A, (1:ℝ) := sum_fiberwise_of_maps_to (fun _ hb => mem_image_of_mem f hb) _
    _ = _ := by simp
  have source : ∀ h∈H, (∑ b∈F h,max (Y b-2) 0)≤
      (∑ b∈(window s M).filter (fun b => f b=h),g b)+ε*((F h).card:ℝ) := by
    intro h hh
    refine le_trans (le_of_eq ?_) (paid h hh)
    apply sum_congr rfl
    intro b hb
    have eq := (mem_filter.mp hb).2
    change max (cappedActualLoad U z (f b)+_ - 2) 0 =
      max (cappedActualLoad U z h+_ - 2) 0
    rw [eq]
  have sub : T⊆J := by
    intro b hb
    obtain ⟨bw,hs⟩ := mem_filter.mp hb
    obtain ⟨a,ha,eq⟩ := mem_image.mp hs
    exact mem_filter.mpr ⟨bw,by change cappedActualLoad U z (f b)<1; rw [← eq]; exact unsat a ha⟩
  rw [sourceEq]
  calc
    _ ≤ ∑ h∈H, ((∑ b∈(window s M).filter (fun b => f b=h),g b)+ε*((F h).card:ℝ)) :=
      sum_le_sum source
    _ = (∑ b∈T,g b)+ε*(A.card:ℝ) := by rw [sum_add_distrib,← targetEq,← mul_sum,cc]
    _ ≤ _ := add_le_add_right (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => le_max_right _ _)) _

end
end Erdos708
