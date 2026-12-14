import Erdos708.GroupCompositeRepair
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat

namespace Erdos708
open Finset

private theorem group_lcm_factorization {ι : Type*} (S : Finset ι) (h : ι→ℕ)
    (p : ℕ) (pos : ∀ i∈S,h i≠0) :
    (S.lcm h).factorization p = S.sup (fun i=>(h i).factorization p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S fresh ih =>
    have rest : ∀ j∈S,h j≠0 := fun j hj=>pos j (mem_insert_of_mem hj)
    have nz : S.lcm h ≠ 0 := by
      intro z
      obtain ⟨j,hj,e⟩ := (Set.mem_image h (↑S : Set ι) 0).mp ((Finset.lcm_eq_zero_iff).mp z)
      exact rest j hj e
    rw [lcm_insert,sup_insert]
    change (Nat.lcm (h i) (S.lcm h)).factorization p = _
    rw [Nat.factorization_lcm (pos i (mem_insert_self ..)) nz,Finsupp.sup_apply,ih rest]

/-- Equation (2.1) for actual positive integer labels, prime by prime.
The right side counts all copies of each prime-power level except one;
the left side is the exact valuation lost when the product is replaced
by the least common multiple. -/
theorem group_prime_level_deficit {ι : Type*} (S : Finset ι) (h : ι→ℕ)
    (p K : ℕ) (hp : p.Prime) (pos : ∀ i∈S,h i≠0)
    (bound : ∀ i∈S,(h i).factorization p≤K) :
    ((∏ i∈S,h i).factorization p:ℝ) - ((S.lcm h).factorization p:ℝ) =
      ∑ j∈Icc 1 K,max (((S.filter (fun i=>p^j∣h i)).card:ℝ)-1) 0 := by
  classical
  let v := S.sup (fun i=>(h i).factorization p)
  let m := fun j : ℕ => (S.filter (fun i=>p^j∣h i)).card
  have vmax : v≤K := Finset.sup_le bound
  have levels : (Icc 1 K).filter (fun j=>0<m j)=Icc 1 v := by
    ext j
    constructor
    · intro hj
      obtain ⟨jk,jn⟩ := mem_filter.mp hj
      obtain ⟨i,hi⟩ := card_pos.mp jn
      obtain ⟨is,div⟩ := mem_filter.mp hi
      have le := (hp.pow_dvd_iff_le_factorization (pos i is)).mp div
      exact mem_Icc.mpr ⟨(mem_Icc.mp jk).1,le.trans (Finset.le_sup (f:=fun i=>(h i).factorization p) is)⟩
    · intro hj
      obtain ⟨j1,jv⟩ := mem_Icc.mp hj
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨j1,jv.trans vmax⟩,?_⟩
      apply card_pos.mpr
      apply Classical.byContradiction
      intro noMem
      have up : v≤j-1 := by
        apply Finset.sup_le
        intro i hi
        have no : ¬p^j∣h i := fun hd=>noMem ⟨i,mem_filter.mpr ⟨hi,hd⟩⟩
        have lt : (h i).factorization p<j :=
          lt_of_not_ge (fun le=>no ((hp.pow_dvd_iff_le_factorization (pos i hi)).mpr le))
        omega
      omega
  have cnt : ((Icc 1 K).filter (fun j=>0<m j)).card=v := by rw [levels]; simp
  have count : (v:ℝ) = ∑ j∈Icc 1 K,if 0<m j then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp [cnt]
  have product : ((∏ i∈S,h i).factorization p:ℝ) = ∑ j∈Icc 1 K,(m j:ℝ) := by
    exact_mod_cast sum_levels_map S h hp pos bound
  rw [group_lcm_factorization S h p pos,product]
  change (∑ j∈Icc 1 K,(m j:ℝ))-(v:ℝ)=_
  rw [count,← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  by_cases z : 0<m j
  · rw [if_pos z,max_eq_left]
    exact sub_nonneg.mpr (by exact_mod_cast (Nat.succ_le_of_lt z))
  · have zero : m j=0 := by omega
    rw [if_neg z]
    change (m j:ℝ)-0=max ((m j:ℝ)-1) 0
    simp [zero]

end Erdos708
