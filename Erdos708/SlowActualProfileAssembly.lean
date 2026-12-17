import Erdos708.SlowActualLargeRare

namespace Erdos708
open Finset
noncomputable section

/-!
Source: `reports/03-transfer/erdos708-slow-density-and-fixed-gap.md`,
§8 (10) and the three boundary payment classes. The source has one exact
unsaturated smooth profile and satisfies the preceding §7 conclusions.
The large-rare class uses only the hinge increment. Its complement uses
the small-rare and no-rare payment, and the two resources telescope.
-/

/-- §8 (10): the exact profile-dependent cutoff in exponential form. -/
theorem slow_actual_profile_rare_cutoff (M h U : ℕ)
    (mp : 0 < M) (hp : 0 < h) (up : 0 < U) :
    let N := (M:ℝ)/h
    let Kh := Real.exp ((Real.log N-2*Real.log (U:ℝ))/3)
    0 < Kh ∧ Kh^3*(U:ℝ)^2=N := by
  intro N Kh
  have np : 0 < N := div_pos (Nat.cast_pos.mpr mp) (Nat.cast_pos.mpr hp)
  have ur : (0:ℝ) < U := Nat.cast_pos.mpr up
  have cube : Kh^3=Real.exp (Real.log N-2*Real.log (U:ℝ)) := by
    dsimp only [Kh]
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    <;> ring
  have square : (U:ℝ)^2=Real.exp (2*Real.log (U:ℝ)) := by
    rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,
      Real.exp_nat_mul,Real.exp_log ur]
  refine ⟨Real.exp_pos _,?_⟩
  rw [cube,square,← Real.exp_add]
  convert Real.exp_log np using 1 <;> congr 1 <;> ring

/-- §8: combine the actual large-rare and small/no-rare payments on one
exact unsaturated profile. The regular-anchor exclusion is required only
on source rows containing a rare divisor, as supplied by §7. -/
theorem slow_actual_exact_profile_boundary_payment
    (A E G : Finset ℕ) (s M h U : ℕ) (ell c ξ P₀ : ℝ) (z : ℕ → ℝ)
    (hp : 0 < h) (hu : 4 ≤ U) (vl : 20 ≤ Real.log (U:ℝ))
    (el : 21 ≤ ell) (cn : 0 ≤ c) (cu : c < 1) (xn : 0 ≤ ξ)
    (zn : ∀ q, 0 ≤ z q)
    (price : ∀ q ∈ primesTo M, 0 ≤ z q ∧ z q ≤ 1)
    (es : E ⊆ primesTo M) (gs : G ⊆ primesTo M)
    (rare : ∀ q ∈ E, U < q) (regular : ∀ q ∈ G, U < q)
    (dis : Disjoint E G)
    (smooth : ∀ q : ℕ, q.Prime → q ∣ h → q ∈ primesTo U)
    (src : A ⊆ window 0 M)
    (profile : ∀ a ∈ A, h ∣ a ∧ ∀ q ∈ primesTo U, ¬q ∣ a/h)
    (single : ∀ a ∈ A, (E.filter (· ∣ a)).card ≤ 1)
    (over : ∀ a ∈ A, 2 < c+((E∪G).filter (· ∣ a)).sum z)
    (reserve : ∀ a ∈ A, ((E∪G).filter (· ∣ a)).prod id ≤ M/h/U^4200)
    (excluded : ∀ a ∈ A, (∃ e ∈ E, e ∣ a) →
      ∀ p ∈ G.filter (· ∣ a), (M/h/U^4200)*p < ((G.filter (· ∣ a)).prod id)^2)
    (second : ∀ (p r : ℕ) (J : List ℕ), p ∈ G →
      (∀ q ∈ J, q ∈ G ∧ q ≤ r) → 4 ≤ r → p*J.prod*r ≤ M →
      z p+(J.map z).sum ≤ 1+ξ)
    (mp : 0 < M) (scale : (U:ℝ)^2 ≤ (M:ℝ)/h)
    (pcut : P₀^3 ≤ (M:ℝ)/h)
    (sieve : Real.exp (200*ell*Real.log (U:ℝ)) ≤ P₀) :
    let Y := fun b : ℕ => c+((E∪G).filter (· ∣ b)).sum z
    let I := (window s M).filter (fun b => h ∣ b ∧
      ∀ q ∈ primesTo U, ¬q ∣ b/h)
    let D := Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
    let α₀ := 5*Real.exp (9/10)*Real.exp (-90*ell)
    let α := α₀+72*D*reciprocalMass E
    α ≤ 1/2 →
    (∑ a ∈ A, max (Y a-2) 0) ≤
      (1+4*α)*(∑ b ∈ I, max (Y b-1) 0)+ξ*(A.card:ℝ) := by
  classical
  intro Y I D α₀ α small
  let N := (M:ℝ)/h
  let Kh := Real.exp ((Real.log N-2*Real.log (U:ℝ))/3)
  let Bh := E.filter (fun e : ℕ => N < (e:ℝ)^3*(U:ℝ)^2)
  let Eh := E \ Bh
  let AhLarge := A.filter (fun a => ∃ e ∈ Bh, e ∣ a)
  let AhRest := A \ AhLarge
  let Y₀ := fun b : ℕ => c+((Eh∪G).filter (· ∣ b)).sum z
  let αh := α₀+72*D*reciprocalMass Eh
  have up : 0 < U := by omega
  have ur : (0:ℝ) < U := Nat.cast_pos.mpr up
  have cutoff : 0 < Kh ∧ Kh^3*(U:ℝ)^2=N :=
    slow_actual_profile_rare_cutoff M h U mp hp up
  have bs : Bh ⊆ E := filter_subset _ _
  have eh : Eh ⊆ E := sdiff_subset
  have largeSub : AhLarge ⊆ A := filter_subset _ _
  have restSub : AhRest ⊆ A := sdiff_subset
  have smallRare (q : ℕ) (qe : q ∈ Eh) : U < q ∧ (q:ℝ) ≤ Kh := by
    obtain ⟨qe,notBig⟩ := mem_sdiff.mp qe
    have bound : (q:ℝ)^3*(U:ℝ)^2 ≤ N := by
      apply le_of_not_gt
      intro big
      exact notBig (mem_filter.mpr ⟨qe,big⟩)
    have cubes : (q:ℝ)^3 ≤ Kh^3 := by
      apply (mul_le_mul_right (pow_pos ur 2)).mp
      exact bound.trans_eq cutoff.2.symm
    exact ⟨rare q qe,
      (pow_le_pow_iff_left₀ (Nat.cast_nonneg q) cutoff.1.le (by decide : (3:ℕ) ≠ 0)).mp cubes⟩
  have elln : 0 ≤ ell := by linarith only [el]
  have logUn : 0 ≤ Real.log (U:ℝ) := by linarith only [vl]
  have p1 : 1 ≤ P₀ :=
    (Real.one_le_exp (by positivity : 0 ≤ 200*ell*Real.log (U:ℝ))).trans sieve
  have threshold : P₀^2 ≤ N :=
    (pow_le_pow_right₀ p1 (by decide : 2 ≤ 3)).trans pcut
  have dp : 0 < D := Real.exp_pos _
  have massn : 0 ≤ reciprocalMass E := sum_nonneg (fun q _ => by positivity)
  have massle : reciprocalMass Eh ≤ reciprocalMass E :=
    sum_le_sum_of_subset_of_nonneg eh (fun q _ _ => by positivity)
  have a0le : α₀ ≤ α := le_add_of_nonneg_right (by positivity)
  have ahle : αh ≤ α :=
    add_le_add_left (mul_le_mul_of_nonneg_left massle (by positivity : 0 ≤ 72*D)) _
  have largePresent (a : ℕ) (aa : a ∈ AhLarge) :
      ∃ e ∈ E, e ∣ a ∧ N < (e:ℝ)^3*(U:ℝ)^2 := by
    obtain ⟨e,ee,ed⟩ := (mem_filter.mp aa).2
    exact ⟨e,bs ee,ed,(mem_filter.mp ee).2⟩
  have largeExcluded (a : ℕ) (aa : a ∈ AhLarge) :
      ∀ p ∈ G.filter (· ∣ a), (M/h/U^4200)*p < ((G.filter (· ∣ a)).prod id)^2 := by
    obtain ⟨e,ee,ed,_⟩ := largePresent a aa
    exact excluded a (largeSub aa) ⟨e,ee,ed⟩
  have largePay : (∑ a ∈ AhLarge, max (Y a-2) 0) ≤
      (1+4*α₀)*(∑ b ∈ I, (max (Y b-1) 0-max (Y₀ b-1) 0))+
        ξ*(AhLarge.card:ℝ) := by
    exact slow_actual_large_rare_increment_payment AhLarge E G s M h U ell c ξ P₀ z
      hp hu vl el cn cu xn zn price es gs rare regular dis smooth (largeSub.trans src)
      (fun a aa => profile a (largeSub aa)) (fun a aa => single a (largeSub aa))
      largePresent (fun a aa => over a (largeSub aa))
      (fun a aa => reserve a (largeSub aa)) largeExcluded second
      (by linarith only [p1]) threshold sieve (a0le.trans small)
  have rareEq (a : ℕ) (aa : a ∈ AhRest) :
      E.filter (· ∣ a)=Eh.filter (· ∣ a) := by
    apply Subset.antisymm
    · intro e em
      obtain ⟨ee,ed⟩ := mem_filter.mp em
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨ee,?_⟩,ed⟩
      intro eb
      exact (mem_sdiff.mp aa).2 (mem_filter.mpr ⟨restSub aa,e,eb,ed⟩)
    · exact filter_subset_filter (fun e => e ∣ a) eh
  have sourceEq (a : ℕ) (aa : a ∈ AhRest) : Y a=Y₀ a := by
    dsimp only [Y,Y₀]
    rw [filter_union,filter_union,rareEq a aa]
  have smallSingle (a : ℕ) (aa : a ∈ AhRest) : (Eh.filter (· ∣ a)).card ≤ 1 :=
    (card_le_card (filter_subset_filter (fun e => e ∣ a) eh)).trans (single a (restSub aa))
  have smallOver (a : ℕ) (aa : a ∈ AhRest) : 2 < Y₀ a := by
    rw [← sourceEq a aa]
    exact over a (restSub aa)
  have smallPay : (∑ a ∈ AhRest, max (Y₀ a-2) 0) ≤
      (1+4*αh)*(∑ b ∈ I, max (Y₀ b-1) 0)+ξ*(AhRest.card:ℝ) := by
    exact slow_actual_small_no_rare_boundary_payment AhRest Eh G s M h U
      ell c ξ Kh P₀ z hp hu vl el cn cu xn zn price (eh.trans es) gs
      smallRare regular (dis.mono eh (Subset.refl G)) smooth (restSub.trans src)
      (fun a aa => profile a (restSub aa)) smallSingle smallOver second mp cutoff.1.le
      cutoff.2.le scale pcut sieve (ahle.trans small)
  have inc : Eh∪G ⊆ E∪G := by
    intro q qm
    rcases mem_union.mp qm with qe|qg
    · exact mem_union_left _ (eh qe)
    · exact mem_union_right _ qg
  have mono (b : ℕ) : Y₀ b ≤ Y b :=
    add_le_add_left (sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter (fun q => q ∣ b) inc) (fun q _ _ => zn q)) c
  have incrementN : 0 ≤ ∑ b ∈ I, (max (Y b-1) 0-max (Y₀ b-1) 0) := by
    apply sum_nonneg
    intro b _
    exact sub_nonneg.mpr (max_le_max (sub_le_sub_right (mono b) 1) le_rfl)
  have baseN : 0 ≤ ∑ b ∈ I, max (Y₀ b-1) 0 :=
    sum_nonneg (fun b _ => le_max_right _ _)
  have largePay' : (∑ a ∈ AhLarge, max (Y a-2) 0) ≤
      (1+4*α)*(∑ b ∈ I, (max (Y b-1) 0-max (Y₀ b-1) 0))+
        ξ*(AhLarge.card:ℝ) :=
    largePay.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by linarith only [a0le]) incrementN) _)
  have smallPay' : (∑ a ∈ AhRest, max (Y a-2) 0) ≤
      (1+4*α)*(∑ b ∈ I, max (Y₀ b-1) 0)+ξ*(AhRest.card:ℝ) := by
    have eq : (∑ a ∈ AhRest, max (Y a-2) 0)=
        ∑ a ∈ AhRest, max (Y₀ a-2) 0 := by
      apply sum_congr rfl
      intro a aa
      rw [sourceEq a aa]
    rw [eq]
    exact smallPay.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by linarith only [ahle]) baseN) _)
  have sourceSplit : (∑ a ∈ AhRest, max (Y a-2) 0)+
      (∑ a ∈ AhLarge, max (Y a-2) 0)=∑ a ∈ A, max (Y a-2) 0 :=
    sum_sdiff largeSub
  have counts : (AhRest.card:ℝ)+(AhLarge.card:ℝ)=A.card := by
    exact_mod_cast card_sdiff_add_card_eq_card largeSub
  have resources : (∑ b ∈ I, (max (Y b-1) 0-max (Y₀ b-1) 0))+
      (∑ b ∈ I, max (Y₀ b-1) 0)=∑ b ∈ I, max (Y b-1) 0 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro b _
    ring
  have paid := add_le_add smallPay' largePay'
  rw [sourceSplit] at paid
  calc
    _ ≤ (1+4*α)*(∑ b ∈ I, max (Y₀ b-1) 0)+ξ*(AhRest.card:ℝ)+
        ((1+4*α)*(∑ b ∈ I, (max (Y b-1) 0-max (Y₀ b-1) 0))+
          ξ*(AhLarge.card:ℝ)) := paid
    _ = (1+4*α)*((∑ b ∈ I, (max (Y b-1) 0-max (Y₀ b-1) 0))+
        (∑ b ∈ I, max (Y₀ b-1) 0))+ξ*((AhRest.card:ℝ)+(AhLarge.card:ℝ)) := by ring
    _ = _ := by rw [resources,counts]

end
end Erdos708
