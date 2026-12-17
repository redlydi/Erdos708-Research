import Erdos708.SlowActualProfileAssembly
import Erdos708.SlowActualSurvivors
import Erdos708.SlowActualSaturation

namespace Erdos708
open Finset
noncomputable section

/-!
Source: `reports/03-transfer/erdos708-slow-density-and-fixed-gap.md`,
§8, the sum over exact smooth profiles and the final source restoration.
The source geometry is the output of §§6–7. Target loads retain all
valuations, and the insignificant-price approximation is used only on
overloaded source rows.
-/

private theorem slow_actual_global_load_nonneg (M : ℕ) (z : ℕ → ℝ)
    (zn : ∀ q, 0 ≤ z q) (b : ℕ) : 0 ≤ slowActualLoad M z b := by
  change 0 ≤ ∑ p ∈ primesTo M, min (z p*(b.factorization p:ℝ)) 1
  exact sum_nonneg (fun p _ => le_min
    (mul_nonneg (zn p) (Nat.cast_nonneg _)) zero_le_one)

/-- §8: sum the actual overload payments over their exact smooth profiles.
The boundary scales are finite per-profile inputs. The target penalty is
the actual capped penalty on every unsaturated target row. -/
theorem slow_actual_global_overload_payment
    (A H P E : Finset ℕ) (s M U : ℕ) (ell ξ P₀ : ℝ) (z : ℕ → ℝ)
    (mp : 0 < M) (hu : 4 ≤ U) (um : U ≤ M)
    (vl : 20 ≤ Real.log (U:ℝ)) (el : 21 ≤ ell) (xn : 0 ≤ ξ)
    (zn : ∀ q, 0 ≤ z q)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1)
    (ps : P ⊆ (primesTo M).filter (fun p => U < p)) (es : E ⊆ P)
    (src : A ⊆ window 0 M) (sub : H ⊆ A)
    (retained : ∀ a ∈ H, let h := slowActualProfile U a
      h^2 ≤ M ∧ slowActualLoad U z h < 1 ∧
        ∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a)
    (over : ∀ a ∈ H, 2 < slowActualLoad U z (slowActualProfile U a)+
      (P.filter (· ∣ a)).sum z)
    (survivors : ∀ a ∈ H,
      (E.filter (· ∣ a)).card ≤ 1 ∧
      (P.filter (· ∣ a)).prod id ≤ M/slowActualProfile U a/U^4200 ∧
      ∀ e ∈ E, e ∣ a → ∀ p ∈ (P\E).filter (· ∣ a),
        (M/slowActualProfile U a/U^4200)*p < (((P\E).filter (· ∣ a)).prod id)^2)
    (second : ∀ (p r : ℕ) (J : List ℕ), p ∈ P\E →
      (∀ q ∈ J, q ∈ P\E ∧ q ≤ r) → 4 ≤ r → p*J.prod*r ≤ M →
      z p+(J.map z).sum ≤ 1+ξ)
    (scales : ∀ a ∈ H,
      (U:ℝ)^2 ≤ (M:ℝ)/slowActualProfile U a ∧
      P₀^3 ≤ (M:ℝ)/slowActualProfile U a)
    (sieve : Real.exp (200*ell*Real.log (U:ℝ)) ≤ P₀) :
    let profile := slowActualProfile U
    let core := slowActualLoad U z
    let Z := slowActualLoad M z
    let Y := fun b : ℕ => core (profile b)+(P.filter (· ∣ b)).sum z
    let Iu := (window s M).filter (fun b => core (profile b) < 1)
    let C := Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
    let α₀ := 5*Real.exp (9/10)*Real.exp (-90*ell)
    let α := α₀+72*C*reciprocalMass E
    α ≤ 1/2 →
    (∑ a ∈ H, max (Y a-2) 0) ≤
      (1+4*α)*(∑ b ∈ Iu, max (Z b-1) 0)+ξ*(H.card:ℝ) := by
  classical
  intro profile core Z Y Iu C α₀ α small
  let G := P\E
  let F := H.image profile
  let S := fun (X : Finset ℕ) (h : ℕ) =>
    X.filter (fun b => h ∣ b ∧ ∀ p ∈ primesTo U, ¬p ∣ b/h)
  have pos (a : ℕ) (aa : a ∈ H) : 0 < a :=
    (mem_Ioc.mp (src (sub aa))).1
  have ipos (b : ℕ) (bw : b ∈ window s M) : 0 < b :=
    (Nat.zero_le s).trans_lt (mem_Ioc.mp bw).1
  have data (h : ℕ) (hh : h ∈ F) :
      0 < h ∧ (∀ p : ℕ, p.Prime → p ∣ h → p ∈ primesTo U) ∧
        core h < 1 ∧ (U:ℝ)^2 ≤ (M:ℝ)/h ∧ P₀^3 ≤ (M:ℝ)/h := by
    obtain ⟨a,aa,rfl⟩ := mem_image.mp hh
    have prof := slowActualProfile_spec U a (pos a aa)
    exact ⟨prof.1,prof.2.2.1,(retained a aa).2.1,(scales a aa).1,(scales a aa).2⟩
  have exactProfile (X : Finset ℕ) (xp : ∀ b ∈ X, 0 < b)
      (h : ℕ) (hh : h ∈ F) (b : ℕ) (bh : b ∈ S X h) : profile b=h := by
    obtain ⟨bx,hd,clean⟩ := mem_filter.mp bh
    exact (slow_exact_profile_partition U b (xp b bx)).unique
      (slowActualProfile_spec U b (xp b bx))
      ⟨(data h hh).1,hd,(data h hh).2.1,clean⟩
  have cover : H ⊆ F.biUnion (S H) := by
    intro a aa
    have prof := slowActualProfile_spec U a (pos a aa)
    exact mem_biUnion.mpr ⟨profile a,mem_image.mpr ⟨a,aa,rfl⟩,
      mem_filter.mpr ⟨aa,prof.2.1,prof.2.2.2⟩⟩
  have bankEq (h : ℕ) (hh : h ∈ F) : S Iu h=S (window s M) h := by
    apply Subset.antisymm
    · intro b bh
      obtain ⟨bu,hd,clean⟩ := mem_filter.mp bh
      exact mem_filter.mpr ⟨(mem_filter.mp bu).1,hd,clean⟩
    · intro b bh
      have eq := exactProfile (window s M) ipos h hh b bh
      obtain ⟨bw,hd,clean⟩ := mem_filter.mp bh
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨bw,?_⟩,hd,clean⟩
      rw [eq]
      exact (data h hh).2.2.1
  have split : E∪G=P := union_sdiff_of_subset es
  have esM : E ⊆ primesTo M := fun p pe => (mem_filter.mp (ps (es pe))).1
  have gsM : G ⊆ primesTo M := fun p pg =>
    (mem_filter.mp (ps (mem_sdiff.mp pg).1)).1
  have rare (p : ℕ) (pe : p ∈ E) : U < p := (mem_filter.mp (ps (es pe))).2
  have regular (p : ℕ) (pg : p ∈ G) : U < p :=
    (mem_filter.mp (ps (mem_sdiff.mp pg).1)).2
  have dis : Disjoint E G := disjoint_sdiff
  have massn : 0 ≤ reciprocalMass E := sum_nonneg (fun p _ => by positivity)
  have cp : 0 < C := Real.exp_pos _
  have an : 0 ≤ α := by dsimp only [α,α₀]; positivity
  have pay (h : ℕ) (hh : h ∈ F) :
      (∑ a ∈ S H h, max (Y a-2) 0) ≤
        (1+4*α)*(∑ b ∈ S Iu h, max (Z b-1) 0)+ξ*((S H h).card:ℝ) := by
    let Yh := fun b : ℕ => core h+(P.filter (· ∣ b)).sum z
    have rowSub : S H h ⊆ H := filter_subset _ _
    have rowEq (a : ℕ) (aa : a ∈ S H h) : profile a=h :=
      exactProfile H pos h hh a aa
    have rowOver (a : ℕ) (aa : a ∈ S H h) :
        2 < core h+((E∪G).filter (· ∣ a)).sum z := by
      rw [split,← rowEq a aa]
      exact over a (rowSub aa)
    have rowReserve (a : ℕ) (aa : a ∈ S H h) :
        ((E∪G).filter (· ∣ a)).prod id ≤ M/h/U^4200 := by
      rw [split,← rowEq a aa]
      exact (survivors a (rowSub aa)).2.1
    have rowExcluded (a : ℕ) (aa : a ∈ S H h) (present : ∃ e ∈ E, e ∣ a) :
        ∀ p ∈ G.filter (· ∣ a), (M/h/U^4200)*p < ((G.filter (· ∣ a)).prod id)^2 := by
      obtain ⟨e,ee,ed⟩ := present
      rw [← rowEq a aa]
      exact (survivors a (rowSub aa)).2.2 e ee ed
    have paid : (∑ a ∈ S H h, max (Yh a-2) 0) ≤
        (1+4*α)*(∑ b ∈ S (window s M) h, max (Yh b-1) 0)+
          ξ*((S H h).card:ℝ) := by
      simpa only [split] using
        (slow_actual_exact_profile_boundary_payment (S H h) E G s M h U ell
          (core h) ξ P₀ z (data h hh).1 hu vl el
          (slow_actual_global_load_nonneg U z zn h) (data h hh).2.2.1 xn
          zn price esM gsM rare regular dis (data h hh).2.1
          ((rowSub.trans sub).trans src)
          (fun a aa => (mem_filter.mp aa).2)
          (fun a aa => (survivors a (rowSub aa)).1)
          rowOver rowReserve rowExcluded second mp (data h hh).2.2.2.1
          (data h hh).2.2.2.2 sieve small)
    have target (b : ℕ) (bh : b ∈ S (window s M) h) : Yh b ≤ Z b := by
      have eq := exactProfile (window s M) ipos h hh b bh
      have lower := (slow_actual_profile_load M U b P z um
        (ipos b (mem_filter.mp bh).1) price ps).1
      change core (profile b)+(P.filter (· ∣ b)).sum z ≤ Z b at lower
      dsimp only [Yh]
      rwa [eq] at lower
    have targetSum : (∑ b ∈ S (window s M) h, max (Yh b-1) 0) ≤
        ∑ b ∈ S (window s M) h, max (Z b-1) 0 :=
      sum_le_sum (fun b bh => max_le_max (sub_le_sub_right (target b bh) 1) le_rfl)
    calc
      _ = ∑ a ∈ S H h, max (Yh a-2) 0 := by
        apply sum_congr rfl
        intro a aa
        dsimp only [Y,Yh]
        rw [rowEq a aa]
      _ ≤ (1+4*α)*(∑ b ∈ S (window s M) h, max (Yh b-1) 0)+
          ξ*((S H h).card:ℝ) := paid
      _ ≤ (1+4*α)*(∑ b ∈ S (window s M) h, max (Z b-1) 0)+
          ξ*((S H h).card:ℝ) :=
        add_le_add_right (mul_le_mul_of_nonneg_left targetSum (by linarith only [an])) _
      _ = _ := by rw [← bankEq h hh]
  exact slow_boundary_sum_exact_profiles H Iu F U Y Z α ξ pos
    (fun b bu => ipos b (mem_filter.mp bu).1)
    (fun h hh => (data h hh).1) (fun h hh => (data h hh).2.1) an cover pay

/-- §8: pass from actual overloads to every surviving unsaturated row.
The load approximation is required only above the fixed overload margin. -/
theorem slow_actual_overload_to_all_unsaturated_payment
    (T Iu : Finset ℕ) (Z Y : ℕ → ℝ) (α ξ δ : ℝ)
    (xn : 0 ≤ ξ) (dn : 0 ≤ δ) :
    let H := T.filter (fun a => 2+δ < Z a)
    (∀ a ∈ H, Z a ≤ Y a+δ) →
    (∑ a ∈ H, max (Y a-2) 0) ≤
      (1+4*α)*(∑ b ∈ Iu, max (Z b-1) 0)+ξ*(H.card:ℝ) →
    (∑ a ∈ T, max (Z a-2) 0) ≤
      (1+4*α)*(∑ b ∈ Iu, max (Z b-1) 0)+(ξ+δ)*(T.card:ℝ) := by
  classical
  intro H approx paid
  have sub : H ⊆ T := filter_subset _ _
  have point (a : ℕ) (aa : a ∈ T) :
      max (Z a-2) 0 ≤ (if a ∈ H then max (Y a-2) 0 else 0)+δ := by
    by_cases ah : a ∈ H
    · rw [if_pos ah]
      apply max_le
      · linarith only [approx a ah,le_max_left (Y a-2) (0:ℝ)]
      · linarith only [dn,le_max_right (Y a-2) (0:ℝ)]
    · rw [if_neg ah,zero_add]
      have low : Z a ≤ 2+δ := by
        apply le_of_not_gt
        intro high
        exact ah (mem_filter.mpr ⟨aa,high⟩)
      exact max_le (by linarith only [low]) dn
  have filterEq : T.filter (fun a => a ∈ H)=H := by
    apply Subset.antisymm
    · intro a aa
      exact (mem_filter.mp aa).2
    · intro a aa
      exact mem_filter.mpr ⟨sub aa,aa⟩
  have main : (∑ a ∈ T, max (Z a-2) 0) ≤
      (∑ a ∈ H, max (Y a-2) 0)+δ*(T.card:ℝ) := by
    calc
      _ ≤ ∑ a ∈ T, ((if a ∈ H then max (Y a-2) 0 else 0)+δ) := sum_le_sum point
      _ = _ := by
        rw [sum_add_distrib,← sum_filter,filterEq,sum_const,nsmul_eq_mul]
        ring
  have cardH : (H.card:ℝ) ≤ T.card := by exact_mod_cast card_le_card sub
  have cost := mul_le_mul_of_nonneg_left cardH xn
  linarith only [main,paid,cost]

/-- §8: actual finite dual restoration after the source deletions.
Saturation uses its actual entropy error; the unsaturated relative error
uses the supplied improved penalty budget. -/
theorem slow_actual_global_boundary_restoration
    (A D P E : Finset ℕ) (s M U : ℕ) (ell ξ δ P₀ budget loss : ℝ) (z : ℕ → ℝ)
    (mp : 0 < M) (hu : 4 ≤ U) (um : U ≤ M)
    (vl : 20 ≤ Real.log (U:ℝ)) (el : 21 ≤ ell) (xn : 0 ≤ ξ) (dn : 0 ≤ δ)
    (zn : ∀ q, 0 ≤ z q)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1)
    (ps : P ⊆ (primesTo M).filter (fun p => U < p)) (es : E ⊆ P)
    (src : A ⊆ window 0 M) (sub : D ⊆ A)
    (half : 2*A.card ≤ M) (ne : A.Nonempty)
    (good : 0 ≤ objective A (window s M) (slowActualLoad M z))
    (retained : ∀ a ∈ D, (slowActualProfile U a)^2 ≤ M ∧
      ∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a)
    (long : ∀ a ∈ D, Real.exp (200*ell*Real.log (U:ℝ))^2 ≤
      (M:ℝ)/slowActualProfile U a)
    (second : ∀ (p r : ℕ) (J : List ℕ), p ∈ P\E →
      (∀ q ∈ J, q ∈ P\E ∧ q ≤ r) → 4 ≤ r → p*J.prod*r ≤ M →
      z p+(J.map z).sum ≤ 1+ξ)
    (sieve : Real.exp (200*ell*Real.log (U:ℝ)) ≤ P₀) :
    let profile := slowActualProfile U
    let core := slowActualLoad U z
    let Z := slowActualLoad M z
    let Y := fun b : ℕ => core (profile b)+(P.filter (· ∣ b)).sum z
    let Iu := (window s M).filter (fun b => core (profile b) < 1)
    let T := D.filter (fun a => core (profile a) < 1)
    let H := T.filter (fun a => 2+δ < Z a)
    let C := Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
    let α₀ := 5*Real.exp (9/10)*Real.exp (-90*ell)
    let α := α₀+72*C*reciprocalMass E
    let satErr := 4*α₀*((A.card:ℝ)*(Real.exp 1*8+Real.log ((M:ℝ)/A.card)))
    (∀ a ∈ H, 2 < Y a) →
    (∀ a ∈ H, (E.filter (· ∣ a)).card ≤ 1 ∧
      (P.filter (· ∣ a)).prod id ≤ M/profile a/U^4200 ∧
      ∀ e ∈ E, e ∣ a → ∀ p ∈ (P\E).filter (· ∣ a),
        (M/profile a/U^4200)*p < (((P\E).filter (· ∣ a)).prod id)^2) →
    (∀ a ∈ H, Z a ≤ Y a+δ) →
    (∀ a ∈ H, (U:ℝ)^2 ≤ (M:ℝ)/profile a ∧ P₀^3 ≤ (M:ℝ)/profile a) →
    α ≤ 1/2 →
    (∑ b ∈ Iu, max (Z b-1) 0) ≤ budget →
    (∑ a ∈ A\D, Z a) ≤ loss →
    objective A (window s M) Z ≤
      2*(A.card:ℝ)+satErr+4*α*budget+(ξ+δ)*(A.card:ℝ)+loss := by
  classical
  intro profile core Z Y Iu T H C α₀ α satErr over survivors approx scales small entropy deleted
  let S := D.filter (fun a => 1 ≤ core (profile a))
  let Is := (window s M).filter (fun b => 1 ≤ core (profile b))
  have tsub : T ⊆ D := filter_subset _ _
  have hsub : H ⊆ T := filter_subset _ _
  have hD : H ⊆ D := hsub.trans tsub
  have retainedH (a : ℕ) (aa : a ∈ H) :
      (profile a)^2 ≤ M ∧ core (profile a) < 1 ∧
        ∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a :=
    ⟨(retained a (hD aa)).1,(mem_filter.mp (hsub aa)).2,(retained a (hD aa)).2⟩
  have overloadPay : (∑ a ∈ H, max (Y a-2) 0) ≤
      (1+4*α)*(∑ b ∈ Iu, max (Z b-1) 0)+ξ*(H.card:ℝ) :=
    slow_actual_global_overload_payment A H P E s M U ell ξ P₀ z mp hu um vl el xn
      zn price ps es src (hD.trans sub) retainedH over survivors second scales sieve small
  have allPay : (∑ a ∈ T, max (Z a-2) 0) ≤
      (1+4*α)*(∑ b ∈ Iu, max (Z b-1) 0)+(ξ+δ)*(T.card:ℝ) :=
    slow_actual_overload_to_all_unsaturated_payment T Iu Z Y α ξ δ xn dn approx overloadPay
  have sat : (∑ a ∈ S, Z a)-(∑ b ∈ Is, max (Z b-1) 0) ≤
      2*(S.card:ℝ)+satErr :=
    slow_actual_saturated_source_payment s M U A D ell z src sub half ne
      (by omega) um vl el price (fun a aa => (retained a aa).2) long good
  have sourceSplit : S∪T=D := by
    ext a
    constructor
    · intro aa
      rcases mem_union.mp aa with aa|aa
      · exact (mem_filter.mp aa).1
      · exact (mem_filter.mp aa).1
    · intro aa
      by_cases high : 1 ≤ core (profile a)
      · exact mem_union_left _ (mem_filter.mpr ⟨aa,high⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨aa,lt_of_not_ge high⟩)
  have sourceDis : Disjoint S T := by
    apply disjoint_left.mpr
    intro a aS aT
    exact (not_lt_of_ge (mem_filter.mp aS).2) (mem_filter.mp aT).2
  have targetSub : Is∪Iu ⊆ window s M := union_subset (filter_subset _ _) (filter_subset _ _)
  have targetDis : Disjoint Is Iu := by
    apply disjoint_left.mpr
    intro b bs bu
    exact (not_lt_of_ge (mem_filter.mp bs).2) (mem_filter.mp bu).2
  have massn : 0 ≤ reciprocalMass E := sum_nonneg (fun p _ => by positivity)
  have cp : 0 < C := Real.exp_pos _
  have an : 0 ≤ α := by dsimp only [α,α₀]; positivity
  have restored := slow_density_restore_boundary A D S T (window s M) Is Iu Z Z
    α (ξ+δ) 0 satErr budget loss an (add_nonneg xn dn) le_rfl
    sub sourceSplit sourceDis targetSub targetDis
    (fun a _ => slow_actual_global_load_nonneg M z zn a) sat allPay
    (fun a _ => le_of_eq (add_zero (Z a)).symm)
    (fun b _ => le_rfl) entropy deleted
  simpa only [add_zero] using restored

end
end Erdos708
