import Erdos708.Deficit
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Lattice
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos708
open Finset

private theorem exists_kernel_direction {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → κ → ℝ) (F : Finset ι) (large : Fintype.card κ < F.card) :
    ∃ u : ι → ℝ, (∀ i ∉ F, u i = 0) ∧ (∃ i, u i ≠ 0) ∧
      ∀ j, ∑ i, u i*a i j = 0 := by
  classical
  have dep : ¬ LinearIndependent ℝ (fun i : F => a i.val) := by
    intro ind
    have le := ind.fintype_card_le_finrank
    rw [Module.finrank_pi_fintype] at le
    exact (not_le_of_gt large) (by simpa using le)
  obtain ⟨v,hv,i,hi⟩ := Fintype.not_linearIndependent_iff.mp dep
  let u := fun i => if h : i ∈ F then v ⟨i,h⟩ else 0
  refine ⟨u,fun i h => dif_neg h,⟨i.val,by simpa [u,i.property] using hi⟩,?_⟩
  intro j
  have e := congrFun hv j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at e
  calc
    _ = ∑ i ∈ F, u i*a i j := by
      symm
      apply sum_subset (subset_univ _)
      intro i _ h
      simp [u,h]
    _ = _ := by
      rw [← sum_attach]
      simpa [u] using e

private theorem exists_boundary_box_move {ι : Type*} [Fintype ι]
    (x u : ι → ℝ) (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (nonzero : ∃ i, u i ≠ 0) (interior : ∀ i, u i ≠ 0 → 0 < x i ∧ x i < 1) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ i, 0 ≤ x i + ε*u i ∧ x i + ε*u i ≤ 1) ∧
      (∃ i, u i ≠ 0 ∧ (x i + ε*u i = 0 ∨ x i + ε*u i = 1)) := by
  classical
  let T := (univ : Finset ι).filter (fun i => u i ≠ 0)
  let g := fun i => if 0 < u i then (1-x i)/u i else x i/(-u i)
  have gp (i : ι) (h : u i ≠ 0) : 0 < g i := by
    by_cases pos : 0 < u i
    · simpa [g,pos] using div_pos (sub_pos.mpr (interior i h).2) pos
    · simpa [g,pos] using div_pos (interior i h).1
        (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt pos) h))
  let S := T.image g
  have ne : S.Nonempty := by
    obtain ⟨i,h⟩ := nonzero
    exact ⟨g i,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩⟩
  let ε := S.min' ne
  obtain ⟨j,hj,eq⟩ := mem_image.mp (min'_mem S ne)
  have εp : 0 < ε := by
    dsimp [ε]
    rw [← eq]
    exact gp j (mem_filter.mp hj).2
  refine ⟨ε,εp,fun i => ?_,⟨j,(mem_filter.mp hj).2,?_⟩⟩
  · by_cases h : u i = 0
    · simpa [h] using box i
    have le : ε ≤ g i := min'_le S (g i) (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)
    by_cases pos : 0 < u i
    · have cap := (le_div_iff₀ pos).mp (by simpa [g,pos] using le)
      exact ⟨add_nonneg (box i).1 (mul_nonneg εp.le pos.le),by linarith only [cap]⟩
    · have neg : u i < 0 := lt_of_le_of_ne (le_of_not_gt pos) h
      have cap := (le_div_iff₀ (neg_pos.mpr neg)).mp (by simpa [g,pos] using le)
      have step := mul_nonpos_of_nonneg_of_nonpos εp.le neg.le
      constructor <;> linarith only [cap,step,(box i).2]
  · by_cases pos : 0 < u j
    · right
      have exactStep := (eq_div_iff pos.ne').mp (by simpa [ε,g,pos] using eq.symm)
      linarith only [exactStep]
    · left
      have neg : u j < 0 := lt_of_le_of_ne (le_of_not_gt pos) (mem_filter.mp hj).2
      have exactStep := (eq_div_iff (neg_pos.mpr neg).ne').mp (by simpa [ε,g,pos] using eq.symm)
      linarith only [exactStep]

/-- Fixed row totals in a finite unit box can be preserved while
reducing total cost and leaving at most one fractional entry per row. -/
theorem sparse_box_solution {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → κ → ℝ) (b : κ → ℝ) (x : ι → ℝ)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (rows : ∀ j, ∑ i, x i*a i j = b j) :
    ∃ y : ι → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
      (∀ j, ∑ i, y i*a i j = b j) ∧ (∑ i, y i) ≤ ∑ i, x i ∧
      ((univ : Finset ι).filter (fun i => 0 < y i ∧ y i < 1)).card ≤ Fintype.card κ := by
  classical
  let Fr := fun y : ι → ℝ => (univ : Finset ι).filter (fun i => 0 < y i ∧ y i < 1)
  let C : Set ℕ := {k | ∃ y : ι → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
    (∀ j, ∑ i, y i*a i j = b j) ∧ (∑ i, y i) ≤ ∑ i, x i ∧ (Fr y).card = k}
  obtain ⟨y,ybox,yr,ycost,hF⟩ := Nat.sInf_mem (s := C) ⟨(Fr x).card,x,box,rows,le_rfl,rfl⟩
  refine ⟨y,ybox,yr,ycost,?_⟩
  change (Fr y).card ≤ Fintype.card κ
  by_contra! large
  obtain ⟨u,outside,ne,direction⟩ := exists_kernel_direction a (Fr y) large
  let v := if (∑ i, u i) ≤ 0 then u else -u
  have out (i : ι) (hi : i ∉ Fr y) : v i = 0 := by
    by_cases h : (∑ i, u i) ≤ 0 <;> simp [v,h,outside i hi]
  have vne : ∃ i, v i ≠ 0 := by
    obtain ⟨i,hi⟩ := ne
    exact ⟨i,by by_cases h : (∑ i, u i) ≤ 0 <;> simp [v,h,hi]⟩
  have vrows (j : κ) : ∑ i, v i*a i j = 0 := by
    by_cases h : (∑ i, u i) ≤ 0
    · simpa [v,h] using direction j
    · simp [v,h,neg_mul,sum_neg_distrib,direction j]
  have vcost : (∑ i, v i) ≤ 0 := by
    by_cases h : (∑ i, u i) ≤ 0
    · simp [v,h]
    · simp [v,h,sum_neg_distrib, le_of_not_ge h]
  have interior (i : ι) (nz : v i ≠ 0) : 0 < y i ∧ y i < 1 := by
    have h : i ∈ Fr y := not_not.mp (fun hi => nz (out i hi))
    exact (mem_filter.mp h).2
  obtain ⟨ε,εp,boxZ,i,inZ,bd⟩ := exists_boundary_box_move y v ybox vne interior
  let z := fun i => y i+ε*v i
  have zr (j : κ) : ∑ i, z i*a i j = b j := by
    simp only [z,add_mul,sum_add_distrib,mul_assoc,← mul_sum]
    rw [yr,vrows,mul_zero,add_zero]
  have zc : (∑ i, z i) ≤ ∑ i, x i := by
    simp only [z,sum_add_distrib,← mul_sum]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos εp.le vcost)).trans ycost
  have sub : Fr z ⊆ Fr y := by
    intro j hj
    by_contra h
    have eq : z j = y j := by simp [z,out j h]
    exact h (mem_filter.mpr ⟨mem_univ _,eq ▸ (mem_filter.mp hj).2⟩)
  have proper : Fr z ⊂ Fr y := by
    apply ssubset_iff_subset_ne.mpr
    refine ⟨sub,?_⟩
    intro eq
    have yes : i ∈ Fr y := mem_filter.mpr ⟨mem_univ _,interior i inZ⟩
    have both := (mem_filter.mp (eq.symm ▸ yes)).2
    change 0 < z i ∧ z i < 1 at both
    change z i = 0 ∨ z i = 1 at bd
    rcases bd with h | h <;> linarith [both.1,both.2]
  exact (not_lt_of_ge (Nat.sInf_le (s := C) (show (Fr z).card ∈ C from ⟨z,boxZ,zr,zc,rfl⟩)))
    (hF ▸ card_lt_card proper)

/-- Rounding a feasible solution inside a finite nonnegative box
costs at most the number of rows. -/
theorem round_nonnegative_box {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → κ → ℝ) (b : κ → ℝ) (x : ι → ℝ)
    (nonneg : ∀ i j, 0 ≤ a i j) (box : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (rows : ∀ j, b j ≤ ∑ i, x i*a i j) :
    ∃ y : Finset ι, (∀ j, b j ≤ ∑ i ∈ y, a i j) ∧
      (y.card : ℝ) ≤ (∑ i, x i) + Fintype.card κ := by
  classical
  obtain ⟨z,zBox,zRows,zCost,zFrac⟩ := sparse_box_solution a (fun j => ∑ i, x i*a i j)
    x box (fun _ => rfl)
  let y := (univ : Finset ι).filter (fun i => 0 < z i)
  let F := (univ : Finset ι).filter (fun i => 0 < z i ∧ z i < 1)
  refine ⟨y,fun j => (rows j).trans ?_,?_⟩
  · rw [← zRows, show (∑ i ∈ y, a i j) = ∑ i, if 0 < z i then a i j else 0 by
      rw [sum_filter]]
    apply sum_le_sum
    intro i _
    by_cases h : 0 < z i
    · rw [if_pos h]
      simpa using mul_le_mul_of_nonneg_right (zBox i).2 (nonneg i j)
    · have zero : z i = 0 := le_antisymm (le_of_not_gt h) (zBox i).1
      simp [zero]
  have e : (y.card : ℝ) ≤ (∑ i, z i) + F.card := by
    have ey : (y.card : ℝ) = ∑ i, if 0 < z i then 1 else 0 :=
      (sum_boole (fun i => 0 < z i) univ).symm
    have ef : (F.card : ℝ) = ∑ i, if 0 < z i ∧ z i < 1 then 1 else 0 :=
      (sum_boole (fun i => 0 < z i ∧ z i < 1) univ).symm
    rw [ey,ef,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have zi := zBox i
    by_cases lo : 0 < z i <;> by_cases hi : z i < 1 <;> simp [lo,hi] <;> linarith
  exact e.trans (add_le_add zCost (by exact_mod_cast zFrac))

/-- A fractional cover of the prime-power levels can be rounded
with at most one unit of cost per level. -/
theorem H_le_fractional_level_cover (A : Finset ℕ) (M s : ℕ) (x : ℕ → ℝ)
    (box : ∀ b ∈ window s M, 0 ≤ x b ∧ x b ≤ 1)
    (rows : ∀ p, p.Prime → ∀ j, 0 < j → p^j ≤ M →
      (countLevel A (p^j) : ℝ) ≤ ∑ b ∈ window s M, if p^j ∣ b then x b else 0) :
    (H M A (window s M) : ℝ) ≤
      (∑ b ∈ window s M, x b) + ((primesTo M).sigma (exponentsTo M)).card := by
  classical
  let I := window s M
  let L := (primesTo M).sigma (exponentsTo M)
  let a := fun (b : I) (u : L) => if u.val.1^u.val.2 ∣ b.val then (1 : ℝ) else 0
  let need := fun u : L => (countLevel A (u.val.1^u.val.2) : ℝ)
  have use (u : L) : need u ≤ ∑ b : I, x b.val*a b u := by
    have hu := mem_sigma.mp u.property
    obtain ⟨_,pp⟩ := mem_filter.mp hu.1
    obtain ⟨js,cap⟩ := mem_filter.mp hu.2
    have e := rows u.val.1 pp u.val.2 (mem_Icc.mp js).1 cap
    simp only [need,a,mul_ite,mul_one,mul_zero]
    exact e.trans_eq (sum_coe_sort I (fun b : ℕ => if u.val.1^u.val.2 ∣ b then x b else 0)).symm
  obtain ⟨Y,hY,cost⟩ := round_nonnegative_box a need (fun b : I => x b.val)
    (fun b u => by dsimp [a]; split <;> norm_num) (fun b => box b.val b.property) use
  let B := Y.image (fun b : I => b.val)
  have sub : B ⊆ I := by
    intro b hb
    obtain ⟨b,_,rfl⟩ := mem_image.mp hb
    exact b.property
  have cov : Covers M A B := by
    intro p pp j jp cap
    have pm : p ≤ M := (Nat.le_pow jp).trans cap
    have jm : j ≤ M := (Nat.lt_pow_self pp.one_lt).le.trans cap
    let u : L := ⟨⟨p,j⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le pm),pp⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨jp,jm⟩,cap⟩⟩⟩
    have e := hY u
    change (countLevel A (p^j) : ℝ) ≤ ∑ b ∈ Y, if p^j ∣ b.val then 1 else 0 at e
    have eq : (countLevel B (p^j) : ℝ) = ∑ b ∈ Y, if p^j ∣ b.val then 1 else 0 := by
      rw [countLevel, ← sum_boole]
      exact sum_image (fun _ _ _ _ e => Subtype.ext e)
    rw [← eq] at e
    exact_mod_cast e
  have h : H M A I ≤ B.card := Nat.sInf_le (show B.card ∈ sizes I (Covers M A) from ⟨B,sub,cov,rfl⟩)
  have hb : (H M A I : ℝ) ≤ Y.card := by
    rw [← card_image_of_injective Y Subtype.val_injective]
    exact_mod_cast h
  refine hb.trans ?_
  simpa only [Fintype.card_coe, sum_coe_sort] using cost

end Erdos708
