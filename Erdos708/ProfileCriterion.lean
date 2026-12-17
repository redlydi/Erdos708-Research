import Erdos708.GlobalCriterion

namespace Erdos708
open Finset
noncomputable section
variable {A R D L : Type*} [Fintype A] [Fintype R] [Fintype D] [Fintype L]

def profileValues (M : R → D → ℝ) (B : R → L → ℝ) (c : D → ℝ)
    (μ t : R → ℝ) (w : L → ℝ) : Set ℝ :=
  {v | ∃ x ∈ Set.Icc (-c) c, maskEval M x ≤ targetHinge B t w ∧
    v = ∑ r, μ r * maskEval M x r}

private theorem value_attained (M : R → D → ℝ) (B : R → L → ℝ) (c : D → ℝ)
    (hc : 0 ≤ c) (μ t : R → ℝ) (w : L → ℝ) :
    IsGreatest (profileValues M B c μ t w) (sSup (profileValues M B c μ t w)) := by
  have h := minorant_minimum M B c hc μ t 0 w
  obtain ⟨x,hx,v,eq⟩ := h.1
  have best : IsGreatest (profileValues M B c μ t w) (∑ r, μ r * maskEval M x r) := by
    refine ⟨⟨x,hx,v,rfl⟩,?_⟩
    rintro _ ⟨y,hy,vy,rfl⟩
    have le := h.2 (show sourcePrice B t 0 w - (∑ r, μ r * maskEval M y r) ∈
      minorantCosts M B c μ t 0 w from ⟨y,hy,vy,rfl⟩)
    linarith only [le,eq]
  rw [best.csSup_eq]
  exact best

variable [DecidableEq A]

def profileMatrix (M : A → R → D → ℝ) (r : A × R) (j : A × D) : ℝ :=
  if r.1 = j.1 then M r.1 r.2 j.2 else 0

omit [Fintype R] in
private theorem eval_block (M : A → R → D → ℝ) (x : A × D → ℝ) (a : A) (r : R) :
    maskEval (profileMatrix M) x (a,r) = maskEval (M a) (fun j => x (a,j)) r := by
  simp [maskEval,profileMatrix,Fintype.sum_prod_type_right,mul_ite]

/-- Formula (8) with separate profile optima, equal to (9) with joint
singleton prices. Extra mask slots can be zero rows of both matrices with
zero source and canonical weights. Unused coefficient slots have radius zero. -/
theorem profile_global_minimax (M : A → R → D → ℝ) (B : A → R → L → ℝ)
    (c : A → D → ℝ) (hc : ∀ a, 0 ≤ c a) (μ s : A → R → ℝ) (t : A → ℝ)
    (b : L → ℝ) (hb : 0 ≤ b) (m : ℝ) (hm : 0 ≤ m) :
    sSup ((fun w => (∑ a, sourcePrice (B a) (fun _ => t a) (s a) w) -
      ∑ a, sSup (profileValues (M a) (B a) (c a) (μ a) (fun _ => t a) w)) '' quotaPrices b m) =
    sSup ((fun ν => sInf (extensionCosts (profileMatrix M) (Function.uncurry B)
      (Function.uncurry c) (Function.uncurry μ) (fun r => t r.1) (Function.uncurry s) b m ν))
      '' Set.Ici 0) := by
  let C := Function.uncurry c
  let E := Function.uncurry B
  let U := Function.uncurry μ
  let T := fun r : A × R => t r.1
  let S := Function.uncurry s
  have cn : 0 ≤ C := fun j => hc j.1 j.2
  rw [← global_minimax_value (profileMatrix M) E C cn U T S b hb m hm]
  apply congrArg (fun f : (L → ℝ) → ℝ => sSup (f '' quotaPrices b m))
  funext w
  have src : sourcePrice E T S w = ∑ a, sourcePrice (B a) (fun _ => t a) (s a) w := by
    unfold sourcePrice
    rw [Fintype.sum_prod_type]
    rfl
  let V := fun a => profileValues (M a) (B a) (c a) (μ a) (fun _ => t a) w
  have best (a : A) : IsGreatest (V a) (sSup (V a)) := value_attained _ _ _ (hc a) _ _ _
  have split (x : A × D → ℝ) : (∑ r, U r * maskEval (profileMatrix M) x r) =
      ∑ a, ∑ r, μ a r * maskEval (M a) (fun j => x (a,j)) r := by
    rw [Fintype.sum_prod_type]
    simp only [eval_block,U,Function.uncurry_apply_pair]
  symm
  apply IsLeast.csInf_eq
  constructor
  · choose x hx valid val using fun a => (best a).1
    refine ⟨Function.uncurry x,⟨fun j => (hx j.1).1 j.2,fun j => (hx j.1).2 j.2⟩,?_,?_⟩
    · rintro ⟨a,r⟩
      rw [eval_block]
      exact valid a r
    · rw [src,split]
      exact congrArg (_ - ·) (sum_congr rfl fun a _ => val a)
  · rintro _ ⟨x,hx,valid,rfl⟩
    rw [src,split]
    apply sub_le_sub_left
    refine sum_le_sum fun a _ => (best a).2 ?_
    refine ⟨fun j => x (a,j),⟨fun j => hx.1 (a,j),fun j => hx.2 (a,j)⟩,?_,rfl⟩
    intro r
    rw [← eval_block]
    exact valid (a,r)

end
end Erdos708
