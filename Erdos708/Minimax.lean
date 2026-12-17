import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos708
open Finset

/-- The compact convex set of payoff vectors can be separated from the
negative orthant only by a nonnegative mixture of coordinates. -/
private theorem payoff_mixture {ι : Type*} [Fintype ι] {C : Set (ι → ℝ)}
    (nc : C.Nonempty) (cc : Convex ℝ C) (kc : IsCompact C)
    (dis : Disjoint (Set.Iic (0 : ι → ℝ)) C) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ x ∈ C, 0 < ∑ i, w i*x i := by
  classical
  obtain ⟨f,u,v,lo,uv,hi⟩ :=
    geometric_hahn_banach_closed_compact (convex_Iic _) isClosed_Iic cc kc dis
  have up : 0 < u := by simpa using lo 0 (Set.mem_Iic.mpr le_rfl)
  let e := fun i : ι => (Pi.single i (1:ℝ) : ι → ℝ)
  let a := fun i => f (e i)
  have an (i : ι) : 0 ≤ a i := by
    by_contra neg
    have h := lt_of_not_ge neg
    have n := div_nonpos_of_nonneg_of_nonpos up.le h.le
    have bd : (u/a i) • e i ≤ (0 : ι → ℝ) := by
      intro j
      change (u/a i)*e i j ≤ 0
      exact mul_nonpos_of_nonpos_of_nonneg n (by simp [e,Pi.single_apply]; split <;> norm_num)
    have r := lo _ bd
    rw [map_smul,smul_eq_mul] at r
    change u / a i * a i < u at r
    rw [div_mul_cancel₀ _ h.ne] at r
    exact lt_irrefl _ r
  have pos (x : ι → ℝ) (hx : x ∈ C) : 0 < ∑ i, a i*x i := by
    have decomp : x = ∑ i, x i • e i := by
      ext j
      simp [sum_apply,e,Pi.single_apply]
    have hf := up.trans (uv.trans (hi x hx))
    rw [decomp,map_sum] at hf
    simpa only [map_smul,smul_eq_mul,a,mul_comm] using hf
  have ap : 0 < ∑ i, a i := by
    apply sum_pos'
    · exact fun i _ => an i
    obtain ⟨x,hx⟩ := nc
    by_contra neg
    have zero (i : ι) := le_antisymm (le_of_not_gt (fun hi => neg ⟨i,mem_univ _,hi⟩)) (an i)
    simpa [zero] using pos x hx
  refine ⟨fun i => a i/(∑ j, a j), fun i => div_nonneg (an i) ap.le, ?_, ?_⟩
  · simp only [div_eq_mul_inv,← sum_mul,mul_inv_cancel₀ ap.ne']
  · intro x hx
    simp_rw [div_mul_eq_mul_div]
    simp only [div_eq_mul_inv,← sum_mul]
    exact mul_pos (pos x hx) (inv_pos.mpr ap)

/-- Minimax in threshold form. The minimizing domain is compact. The
maximizing domain need not be bounded. The payoff is separately affine. -/
theorem affine_minimax {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F]
    {X : Set E} {Y : Set F} (nx : X.Nonempty) (cx : Convex ℝ X)
    (kx : IsCompact X) (cy : Convex ℝ Y) (f : E → F → ℝ)
    (cont : ∀ y, Continuous (fun x => f x y))
    (ax : ∀ x z y (a b : ℝ), a+b = 1 →
      f (a • x + b • z) y = a*f x y+b*f z y)
    (ay : ∀ x y z (a b : ℝ), a+b = 1 →
      f x (a • y + b • z) = a*f x y+b*f x z)
    (K : ℝ) (h : ∀ y ∈ Y, ∃ x ∈ X, f x y ≤ K) :
    ∃ x ∈ X, ∀ y ∈ Y, f x y ≤ K := by
  classical
  let H := fun y : Y => {x | f x y.val ≤ K}
  have closed (y : Y) : IsClosed (H y) := isClosed_le (cont _) continuous_const
  suffices fin : ∀ J : Finset Y, (X ∩ ⋂ j ∈ J, H j).Nonempty by
    obtain ⟨x,hx,hy⟩ := kx.inter_iInter_nonempty H closed fin
    exact ⟨x,hx,fun y hy' => Set.mem_iInter.mp hy ⟨y,hy'⟩⟩
  intro J
  let g := fun (x : E) (i : J) => f x i.val.val - K
  have cg : Convex ℝ (g '' X) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨z,hz,rfl⟩ a b ha hb ab
    refine ⟨_,cx hx hz ha hb ab,?_⟩
    ext i
    simp only [g,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ax _ _ _ _ _ ab]
    linear_combination K*ab
  have kg : IsCompact (g '' X) :=
    kx.image (continuous_pi fun i => (cont _).sub continuous_const)
  by_contra bad
  have dis : Disjoint (Set.Iic (0 : J → ℝ)) (g '' X) := by
    apply Set.disjoint_left.mpr
    rintro _ negative ⟨x,hx,rfl⟩
    apply bad
    refine ⟨x,hx,Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => ?_⟩
    exact sub_nonpos.mp (show g x ⟨i,hi⟩ ≤ 0 from negative ⟨i,hi⟩)
  obtain ⟨w,nonneg,total,strict⟩ := payoff_mixture (nx.image g) cg kg dis
  let p := fun (y : F) (x : E) => f x y - K
  have cp : Convex ℝ (p '' Y) := by
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ a b ha hb ab
    refine ⟨_,cy hy hz ha hb ab,?_⟩
    ext x
    simp only [p,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ay _ _ _ _ _ ab]
    linear_combination K*ab
  obtain ⟨y,hy,eq⟩ := cp.sum_mem (fun i _ => nonneg i) total
    (z := fun i : J => p i.val.val) (fun i _ => ⟨_,i.val.property,rfl⟩)
  obtain ⟨x,hx,hxy⟩ := h y hy
  have e := congrFun eq x
  simp only [sum_apply,Pi.smul_apply,smul_eq_mul,p] at e
  exact (not_lt_of_ge (sub_nonpos.mpr hxy)) (e.symm ▸ strict (g x) ⟨x,hx,rfl⟩)

end Erdos708
