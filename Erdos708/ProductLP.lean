import Erdos708.Minimax
import Erdos708.WeightedStability

namespace Erdos708
open Finset
noncomputable section

def valuationDeficit (A I : Finset ℕ) (x : ℕ → ℝ) (p : ℕ) : ℝ :=
  (∑ a ∈ A, (a.factorization p : ℝ)) - ∑ b ∈ I, x b * (b.factorization p : ℝ)

/-- The slack at its least permitted value for a given fractional selection. -/
def productLPCost (A I P : Finset ℕ) (x : ℕ → ℝ) : ℝ :=
  (∑ b ∈ I, x b) + ∑ p ∈ P, max (valuationDeficit A I x p) 0

private def game (A I P : Finset ℕ) (x w : ℕ → ℝ) : ℝ :=
  (∑ b ∈ I, x b) + ∑ p ∈ P, w p * valuationDeficit A I x p

private theorem game_eq (A I P : Finset ℕ) (x w : ℕ → ℝ) :
    let X := load P (fun b p => (b.factorization p : ℝ)) w
    game A I P x w = (∑ a ∈ A, X a) - ∑ b ∈ I, x b*(X b-1) := by
  dsimp only [game,valuationDeficit,load]
  simp only [mul_sub,mul_sum,sum_sub_distrib,mul_one]
  rw [sum_comm (s := A),sum_comm (s := I) (t := P)]
  simp only [mul_left_comm (x _) (w _)]
  ring

private def pick (r : ℝ) := if 0 < r then (1:ℝ) else 0

private theorem pick_box (r : ℝ) : 0 ≤ pick r ∧ pick r ≤ 1 := by
  unfold pick
  split <;> simp

private theorem pick_mul (r : ℝ) : pick r * r = max r 0 := by
  by_cases h : 0 < r
  · simp [pick,h,max_eq_left h.le]
  · simp [pick,h,max_eq_right (le_of_not_gt h)]

private theorem box_mul {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (r : ℝ) : x*r ≤ max r 0 := by
  rcases le_total r 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos hx.1 h).trans (le_max_right _ _)
  · exact (mul_le_of_le_one_left h hx.2).trans (le_max_left _ _)

/-- Strong duality for the valuation LP. The nonnegative correction variables
are eliminated pointwise by their positive parts. Both optima are attained. -/
theorem product_lp_duality (A I P : Finset ℕ) :
    (∃ w : ℕ → ℝ, (∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) ∧
      weightedOptimum A I P =
        objective A I (load P (fun b p => (b.factorization p : ℝ)) w)) ∧
    (∃ x : ℕ → ℝ, (∀ b ∈ I, 0 ≤ x b ∧ x b ≤ 1) ∧
      productLPCost A I P x = weightedOptimum A I P) ∧
    (∀ x : ℕ → ℝ, (∀ b ∈ I, 0 ≤ x b ∧ x b ≤ 1) →
      weightedOptimum A I P ≤ productLPCost A I P x) := by
  classical
  let B := Set.Icc (0 : ℕ → ℝ) 1
  let X := fun w => load P (fun (b : ℕ) p => (b.factorization p : ℝ)) w
  let D := fun w => objective A I (X w)
  have nb : B.Nonempty := ⟨0,le_rfl,zero_le_one⟩
  have cb : Convex ℝ B := convex_Icc _ _
  have kb : IsCompact B := isCompact_Icc
  have xc (b : ℕ) : Continuous (fun w => X w b) :=
    continuous_finset_sum _ fun p _ => (continuous_apply p).mul continuous_const
  have dc : Continuous D := (continuous_finset_sum A fun a _ => xc a).sub
    (continuous_finset_sum I fun b _ => ((xc b).sub continuous_const).max continuous_const)
  obtain ⟨u,hu,opt⟩ := kb.exists_isMaxOn nb dc.continuousOn
  have eq : weightedOptimum A I P = D u := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨u,fun p _ => ⟨hu.1 p,hu.2 p⟩,rfl⟩,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    let w' := fun p => if p ∈ P then w p else 0
    have box (p : ℕ) : 0 ≤ w' p ∧ w' p ≤ 1 := by
      by_cases hp : p ∈ P
      · simpa [w',hp] using hw p hp
      · simp [w',hp]
    have same : X w = X w' := by
      funext b
      exact sum_congr rfl (fun p hp => by simp [w',hp])
    change D w ≤ D u
    have b' : w' ∈ B := ⟨fun p => (box p).1,fun p => (box p).2⟩
    exact (congrArg (objective A I) same).le.trans (opt b')
  rw [eq]
  have weak (x : ℕ → ℝ) (hx : ∀ b ∈ I, 0 ≤ x b ∧ x b ≤ 1) :
      D u ≤ productLPCost A I P x := by
    calc
      _ ≤ game A I P x u := by
        rw [game_eq]
        exact sub_le_sub_left (sum_le_sum fun b hb => box_mul (hx b hb) _) _
      _ ≤ _ := add_le_add_left
        (sum_le_sum fun p _ => box_mul ⟨hu.1 p,hu.2 p⟩ _) _
  refine ⟨⟨u,fun p _ => ⟨hu.1 p,hu.2 p⟩,rfl⟩,?_,weak⟩
  have gc (w : ℕ → ℝ) : Continuous (fun x => game A I P x w) :=
    (continuous_finset_sum I fun i _ => continuous_apply i).add
      (continuous_finset_sum P fun p _ => continuous_const.mul
        (continuous_const.sub (continuous_finset_sum I fun i _ =>
          (continuous_apply i).mul continuous_const)))
  have ax (x z w : ℕ → ℝ) (a b : ℝ) (ab : a+b = 1) :
      game A I P (a • x + b • z) w = a*game A I P x w + b*game A I P z w := by
    simp only [game_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,
      mul_assoc,← mul_sum]
    linear_combination -(∑ i ∈ A, X w i)*ab
  have ay (x w v : ℕ → ℝ) (a b : ℝ) (ab : a+b = 1) :
      game A I P x (a • w + b • v) = a*game A I P x w + b*game A I P x v := by
    simp only [game,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,
      mul_assoc,← mul_sum]
    linear_combination -(∑ i ∈ I, x i)*ab
  have response (w : ℕ → ℝ) (hw : w ∈ B) : ∃ x ∈ B, game A I P x w ≤ D u := by
    let x := fun i => pick (X w i - 1)
    refine ⟨x,⟨fun i => (pick_box _).1,fun i => (pick_box _).2⟩,?_⟩
    refine le_trans ?_ (show D w ≤ D u from opt hw)
    rw [game_eq]
    simp only [D,objective,x,X,pick_mul,le_refl]
  obtain ⟨x,hx,sol⟩ := affine_minimax nb cb kb cb (game A I P) gc ax ay (D u) response
  have box (i : ℕ) (_ : i ∈ I) : 0 ≤ x i ∧ x i ≤ 1 := ⟨hx.1 i,hx.2 i⟩
  refine ⟨x,box,le_antisymm ?_ (weak x box)⟩
  have upper := sol (fun p => pick (valuationDeficit A I x p))
    ⟨fun p => (pick_box _).1,fun p => (pick_box _).2⟩
  simpa only [game,pick_mul,productLPCost] using upper

end
end Erdos708
