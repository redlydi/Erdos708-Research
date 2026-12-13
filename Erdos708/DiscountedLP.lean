import Erdos708.ProductLP
import Erdos708.LowMomentCompletion

namespace Erdos708
open Finset
noncomputable section

def discountedDual (A I P : Finset ℕ) (v : ℕ → ℕ → ℕ) (c w : ℕ → ℝ) :=
  let X := load P (fun b p => (v b p : ℝ)) w
  (∑ a ∈ A, X a) - ∑ b ∈ I, max (X b-c b) 0

def discountedCost (I : Finset ℕ) (c x : ℕ → ℝ) := ∑ b ∈ I, c b*x b

private def discountGame (A I P : Finset ℕ) (v : ℕ → ℕ → ℕ) (c x w : ℕ → ℝ) :=
  discountedCost I c x +
    ∑ p ∈ P, w p*((∑ a ∈ A, (v a p : ℝ)) - ∑ b ∈ I, x b*(v b p : ℝ))

private theorem discount_game_eq (A I P : Finset ℕ) (v : ℕ → ℕ → ℕ) (c x w : ℕ → ℝ) :
    let X := load P (fun b p => (v b p : ℝ)) w
    discountGame A I P v c x w =
      (∑ a ∈ A, X a) - ∑ b ∈ I, x b*(X b-c b) := by
  dsimp only [discountGame,discountedCost,load]
  simp only [mul_sub,mul_sum,sum_sub_distrib,mul_one]
  rw [sum_comm (s := A),sum_comm (s := I) (t := P)]
  simp only [mul_left_comm (x _) (w _),mul_comm (x _) (c _)]
  ring

private def discountPick (r : ℝ) := if 0 < r then (1:ℝ) else 0

private theorem discount_pick_box (r : ℝ) : 0 ≤ discountPick r ∧ discountPick r ≤ 1 := by
  unfold discountPick
  split <;> simp

private theorem discount_pick_mul (r : ℝ) : discountPick r*r = max r 0 := by
  by_cases h : 0 < r
  · simp [discountPick,h,max_eq_left h.le]
  · simp [discountPick,h,max_eq_right (le_of_not_gt h)]

private theorem discount_box_mul {x : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (r : ℝ) :
    x*r ≤ max r 0 := by
  rcases le_total r 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos hx.1 h).trans (le_max_right _ _)
  · exact (mul_le_of_le_one_left h hx.2).trans (le_max_left _ _)

theorem discounted_price_cap (A I P : Finset ℕ) (v : ℕ → ℕ → ℕ) (c w : ℕ → ℝ)
    (cap : ∀ b ∈ I, c b ≤ 1) (wp : ∀ p ∈ P, 0 ≤ w p)
    (dom : ∀ p ∈ P, (∑ a ∈ A, (v a p : ℝ)) ≤ ∑ b ∈ I, (v b p : ℝ)) :
    discountedDual A I P v c w ≤ discountedDual A I P v c (fun p => min (w p) 1) := by
  let u := fun p => min (w p) 1
  let X := load P (fun b p => (v b p : ℝ)) w
  let Y := load P (fun b p => (v b p : ℝ)) u
  have up (p : ℕ) (hp : p ∈ P) : 0 ≤ u p := le_min (wp p hp) zero_le_one
  have delta (b : ℕ) : (∑ p ∈ P, (w p-u p)*(v b p : ℝ)) = X b-Y b := by
    simp [X,Y,load,sub_mul,sum_sub_distrib]
  have totals (S : Finset ℕ) :
      (∑ p ∈ P, (w p-u p)*(∑ b ∈ S, (v b p : ℝ))) = ∑ b ∈ S, (X b-Y b) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => delta b
  have mono (b : ℕ) : Y b ≤ X b :=
    sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  have rowPay (b : ℕ) (hb : b ∈ I) :
      max (X b-c b) 0 - max (Y b-c b) 0 = X b-Y b := by
    by_cases h : ∃ p ∈ P, 1 < w p ∧ 0 < v b p
    · obtain ⟨p,hp,hw,hv⟩ := h
      have term : 1 ≤ u p*(v b p : ℝ) := by
        unfold u
        rw [min_eq_right hw.le,one_mul]
        exact_mod_cast (Nat.succ_le_iff.mpr hv)
      have lo : 1 ≤ Y b := term.trans (single_le_sum (f := fun p => u p*(v b p : ℝ))
        (fun p hp => mul_nonneg (up p hp) (by positivity)) hp)
      rw [max_eq_left (by linarith [cap b hb,mono b]),
          max_eq_left (by linarith [cap b hb])]
      ring
    · have eq : X b = Y b := by
        apply sum_congr rfl
        intro p hp
        by_cases hwp : w p ≤ 1
        · simp [u,min_eq_left hwp]
        · have z : v b p = 0 := by
            by_contra nz
            exact h ⟨p,hp,lt_of_not_ge hwp,Nat.pos_of_ne_zero nz⟩
          simp [z]
      rw [eq,sub_self,sub_self]
  have gains : 0 ≤ ∑ p ∈ P, (w p-u p)*
      ((∑ b ∈ I, (v b p : ℝ)) - ∑ a ∈ A, (v a p : ℝ)) :=
    sum_nonneg fun p hp => mul_nonneg (sub_nonneg.mpr (min_le_left _ _))
      (sub_nonneg.mpr (dom p hp))
  simp only [mul_sub,sum_sub_distrib] at gains
  rw [totals I,totals A] at gains
  simp only [sum_sub_distrib] at gains
  have pay : (∑ b ∈ I, max (X b-c b) 0) - ∑ b ∈ I, max (Y b-c b) 0 =
      (∑ b ∈ I, X b) - ∑ b ∈ I, Y b := by
    rw [← sum_sub_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun b hb => rowPay b hb
  change (∑ a ∈ A, X a) - (∑ b ∈ I, max (X b-c b) 0) ≤
    (∑ a ∈ A, Y a) - ∑ b ∈ I, max (Y b-c b) 0
  linarith only [gains,pay]

theorem discounted_valuation_duality (A I P : Finset ℕ) (v : ℕ → ℕ → ℕ) (c : ℕ → ℝ)
    (cp : ∀ b ∈ I, 0 ≤ c b ∧ c b ≤ 1)
    (dom : ∀ p ∈ P, (∑ a ∈ A, (v a p : ℝ)) ≤ ∑ b ∈ I, (v b p : ℝ)) :
    ∃ w x : ℕ → ℝ,
      (∀ p, 0 ≤ w p ∧ w p ≤ 1) ∧ (∀ b, 0 ≤ x b ∧ x b ≤ 1) ∧
      (∀ p ∈ P, (∑ a ∈ A, (v a p : ℝ)) ≤ ∑ b ∈ I, x b*(v b p : ℝ)) ∧
      discountedDual A I P v c w = discountedCost I c x ∧
      (∀ u : ℕ → ℝ, (∀ p, 0 ≤ u p) →
        discountedDual A I P v c u ≤ discountedDual A I P v c w) ∧
      (∀ y : ℕ → ℝ, (∀ b, 0 ≤ y b ∧ y b ≤ 1) →
        (∀ p ∈ P, (∑ a ∈ A, (v a p : ℝ)) ≤ ∑ b ∈ I, y b*(v b p : ℝ)) →
        discountedCost I c x ≤ discountedCost I c y) := by
  classical
  let B := Set.Icc (0 : ℕ → ℝ) 1
  let X := fun w => load P (fun b p => (v b p : ℝ)) w
  let D := discountedDual A I P v c
  let C := discountedCost I c
  let g := discountGame A I P v c
  have nb : B.Nonempty := ⟨0,le_rfl,zero_le_one⟩
  have cb : Convex ℝ B := convex_Icc _ _
  have kb : IsCompact B := isCompact_Icc
  have xc (b : ℕ) : Continuous (fun w => X w b) :=
    continuous_finset_sum _ fun p _ => (continuous_apply p).mul continuous_const
  have dc : Continuous D := (continuous_finset_sum A fun a _ => xc a).sub
    (continuous_finset_sum I fun b _ => ((xc b).sub continuous_const).max continuous_const)
  obtain ⟨u,hu,opt⟩ := kb.exists_isMaxOn nb dc.continuousOn
  have optAll (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) : D w ≤ D u := by
    let w' := fun p => min (w p) 1
    have box : w' ∈ B :=
      ⟨fun p => le_min (hw p) zero_le_one,fun p => min_le_right _ _⟩
    exact (discounted_price_cap A I P v c w (fun b hb => (cp b hb).2)
      (fun p _ => hw p) dom).trans (opt box)
  have weak (x : ℕ → ℝ) (hx : x ∈ B)
      (feas : ∀ p ∈ P, (∑ a ∈ A, (v a p : ℝ)) ≤ ∑ b ∈ I, x b*(v b p : ℝ)) :
      D u ≤ C x := by
    calc
      _ ≤ g x u := by
        dsimp only [g,D,discountedDual]
        rw [discount_game_eq]
        exact sub_le_sub_left (sum_le_sum fun b _ => discount_box_mul ⟨hx.1 b,hx.2 b⟩ _) _
      _ ≤ _ := by
        dsimp only [g,C,discountGame]
        exact add_le_of_nonpos_right (sum_nonpos fun p hp =>
          mul_nonpos_of_nonneg_of_nonpos (hu.1 p) (sub_nonpos.mpr (feas p hp)))
  have gc (w : ℕ → ℝ) : Continuous (fun x => g x w) :=
    (continuous_finset_sum I fun i _ => continuous_const.mul (continuous_apply i)).add
      (continuous_finset_sum P fun p _ => continuous_const.mul
        (continuous_const.sub (continuous_finset_sum I fun i _ =>
          (continuous_apply i).mul continuous_const)))
  have ax (x z w : ℕ → ℝ) (a b : ℝ) (ab : a+b = 1) :
      g (a • x + b • z) w = a*g x w + b*g z w := by
    simp only [g,discount_game_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,
      mul_assoc,← mul_sum]
    linear_combination -(∑ i ∈ A, X w i)*ab
  have ay (x w v' : ℕ → ℝ) (a b : ℝ) (ab : a+b = 1) :
      g x (a • w + b • v') = a*g x w + b*g x v' := by
    simp only [g,discountGame,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,
      mul_assoc,← mul_sum]
    linear_combination -(discountedCost I c x)*ab
  have response (w : ℕ → ℝ) (hw : w ∈ Set.Ici (0 : ℕ → ℝ)) : ∃ x ∈ B, g x w ≤ D u := by
    let x := fun i => discountPick (X w i-c i)
    refine ⟨x,⟨fun i => (discount_pick_box _).1,fun i => (discount_pick_box _).2⟩,?_⟩
    refine le_trans ?_ (optAll w (fun p => hw p))
    dsimp only [g]
    rw [discount_game_eq]
    simp only [D,discountedDual,x,X,discount_pick_mul,le_refl]
  obtain ⟨x,hx,sol⟩ := affine_minimax nb cb kb (convex_Ici (0 : ℕ → ℝ))
    g gc ax ay (D u) response
  have upper : C x ≤ D u := by
    have h := sol 0 (Set.mem_Ici.mpr le_rfl)
    simpa [g,discountGame,C] using h
  have feas (p : ℕ) (hp : p ∈ P) :
      (∑ a ∈ A, (v a p : ℝ)) ≤ ∑ b ∈ I, x b*(v b p : ℝ) := by
    by_contra! bad
    let gap := (∑ a ∈ A, (v a p : ℝ)) - ∑ b ∈ I, x b*(v b p : ℝ)
    have gp : 0 < gap := sub_pos.mpr bad
    let t := (D u-C x+1)/gap
    have tp : 0 ≤ t := div_nonneg (by linarith) gp.le
    let w := fun j => if j=p then t else 0
    have wn : w ∈ Set.Ici (0 : ℕ → ℝ) := by
      intro j
      dsimp [w]
      split <;> first | exact tp | exact le_rfl
    have h := sol w wn
    dsimp only [g,discountGame] at h
    rw [sum_eq_single_of_mem p hp (by intro j _ ne; simp [w,ne])] at h
    simp only [w,if_pos rfl] at h
    change C x+t*gap ≤ D u at h
    have e : t*gap = D u-C x+1 := by
      unfold t
      exact div_mul_cancel₀ _ gp.ne'
    linarith only [h,e]
  have eq : D u = C x := le_antisymm (weak x hx feas) upper
  refine ⟨u,x,fun p => ⟨hu.1 p,hu.2 p⟩,fun b => ⟨hx.1 b,hx.2 b⟩,feas,eq,optAll,?_⟩
  intro y hy hf
  exact eq.symm.le.trans (weak y ⟨fun b => (hy b).1,fun b => (hy b).2⟩ hf)

end
end Erdos708
