import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

namespace Erdos708
open Finset
variable {ι : Type*} [DecidableEq ι]

private def Balanced (x : ι → ℕ) (G T : Finset ι) : Prop :=
  ∀ i ∈ G, G.prod x ≤ T.prod x * x i

private theorem extend_atom (x : ι → ℕ) {a : ι} {G T : Finset ι}
    (outside : a ∉ G ∪ T) (small : G.prod x ≤ T.prod x)
    (least : ∀ i ∈ G ∪ T, x a ≤ x i) (pos : 0 < x a)
    (other : Balanced x T G) :
    Balanced x (insert a G) T ∧ Balanced x T (insert a G) := by
  have fresh : a ∉ G := fun h => outside (mem_union_left T h)
  constructor
  · intro i hi
    rw [prod_insert fresh, Nat.mul_comm (x a)]
    apply Nat.mul_le_mul small
    rcases mem_insert.mp hi with rfl | hi
    · exact le_rfl
    · exact least i (mem_union_left T hi)
  · intro i hi
    rw [prod_insert fresh]
    exact (other i hi).trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ pos))

/-- Multiplicative split of arbitrary labelled atoms, retaining each atom
as a whole. Process the least atom last by removing it before recursion. -/
theorem atom_partition (x : ι → ℕ) (S : Finset ι) (pos : ∀ i ∈ S, 0 < x i) :
    ∃ G T : Finset ι, Disjoint G T ∧ G ∪ T = S ∧
      (∀ i ∈ G, (G.prod x)^2 ≤ S.prod x * x i) ∧
      (∀ i ∈ T, (T.prod x)^2 ≤ S.prod x * x i) := by
  have aux (S : Finset ι) (pos : ∀ i ∈ S, 0 < x i) :
      ∃ G T : Finset ι, Disjoint G T ∧ G ∪ T = S ∧ Balanced x G T ∧ Balanced x T G := by
    induction S using Finset.strongInduction with
    | H S ih =>
      rcases S.eq_empty_or_nonempty with rfl | ne
      · exact ⟨∅, ∅, by simp, by simp, by simp [Balanced], by simp [Balanced]⟩
      obtain ⟨a, ha, least⟩ := S.exists_min_image x ne
      obtain ⟨G,T,dis,un,bg,bt⟩ := ih (S.erase a) (erase_ssubset ha)
        (fun i hi => pos i (mem_of_mem_erase hi))
      have outside : a ∉ G ∪ T := by rw [un]; simp
      have smallest : ∀ i ∈ G ∪ T, x a ≤ x i := by
        intro i hi
        rw [un] at hi
        exact least i (mem_of_mem_erase hi)
      have join : insert a (G ∪ T) = S := un ▸ insert_erase ha
      rcases le_total (G.prod x) (T.prod x) with le | le
      · obtain ⟨g,t⟩ := extend_atom x outside le smallest (pos a ha) bt
        exact ⟨_,_,disjoint_insert_left.mpr ⟨fun h => outside (mem_union_right G h),dis⟩,
          by rw [insert_union, join],g,t⟩
      · obtain ⟨t,g⟩ := extend_atom x (by simpa [union_comm T G] using outside)
          le (by simpa [union_comm T G] using smallest) (pos a ha) bg
        exact ⟨_,_,disjoint_insert_left.mpr ⟨fun h => outside (mem_union_left T h),dis.symm⟩,
          by rw [insert_union, union_comm T G, join],t,g⟩
  obtain ⟨G,T,dis,un,g,t⟩ := aux S pos
  refine ⟨G,T,dis,un,?_,?_⟩
  · intro i hi
    rw [← un, prod_union dis, pow_two, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (g i hi)
  · intro i hi
    rw [← un, prod_union dis, Nat.mul_comm (G.prod x), pow_two, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (t i hi)

/-- A block with at least two atoms has its cube bounded by the square of M
when its atom inequalities are inherited from an input bounded by M. -/
theorem mixed_atom_cube (x : ι → ℕ) (G : Finset ι) (M : ℕ)
    (pos : ∀ i ∈ G, 0 < x i) (mixed : 2 ≤ G.card)
    (bound : ∀ i ∈ G, (G.prod x)^2 ≤ M * x i) : (G.prod x)^3 ≤ M^2 := by
  obtain ⟨i,hi,least⟩ := G.exists_min_image x (card_pos.mp (by omega))
  have card : 0 < (G.erase i).card := by rw [card_erase_of_mem hi]; omega
  obtain ⟨j,hj⟩ := card_pos.mp card
  have hjG := mem_of_mem_erase hj
  have mono : x j ≤ (G.erase i).prod x := by
    simpa using (prod_le_prod_of_subset_of_one_le'
      (singleton_subset_iff.mpr hj) (fun k hk _ => pos k (mem_of_mem_erase hk)))
  have sq : (x i)^2 ≤ G.prod x := by
    rw [← prod_erase_mul G x hi, pow_two]
    exact Nat.mul_le_mul_right _ ((least j hjG).trans mono)
  have ppos : 0 < G.prod x := Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr
    fun i hi => (pos i hi).ne')
  refine Nat.le_of_mul_le_mul_right (c := G.prod x) ?_ ppos
  calc (G.prod x)^3 * G.prod x = (G.prod x)^2 * (G.prod x)^2 := by
         simp [pow_succ, Nat.mul_assoc]
       _ ≤ (M*x i)*(M*x i) := Nat.mul_le_mul (bound i hi) (bound i hi)
       _ = M^2 * (x i)^2 := by simp [pow_two, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
       _ ≤ M^2 * G.prod x := Nat.mul_le_mul_left _ sq

/-- An arithmetic atom partition. The two mixed-block bounds are expressed
as cube inequalities, avoiding roots and preserving the integer statement. -/
theorem prime_power_atom_split (a : ℕ) (ha : 0 < a) :
    ∃ G T : Finset ℕ, Disjoint G T ∧ G ∪ T = a.primeFactors ∧
      let x := fun p : ℕ => p ^ a.factorization p
      G.prod x * T.prod x = a ∧
      (∀ B ∈ [G,T], (∀ p ∈ B, (B.prod x)^2 ≤ a*x p) ∧
        (2 ≤ B.card → (B.prod x)^3 ≤ a^2)) := by
  let x := fun p : ℕ => p ^ a.factorization p
  have pos : ∀ i ∈ a.primeFactors, 0 < x i := fun i hi =>
    pow_pos (Nat.prime_of_mem_primeFactors hi).pos _
  have product : a.primeFactors.prod x = a := Nat.factorization_prod_pow_eq_self ha.ne'
  obtain ⟨G,T,dis,un,g,t⟩ := atom_partition x a.primeFactors pos
  rw [product] at g t
  refine ⟨G,T,dis,un,?_,?_⟩
  · rw [← prod_union dis, un]
    exact product
  · intro B hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨g, fun h => mixed_atom_cube x B a (fun i hi => pos i (un ▸ mem_union_left T hi)) h g⟩
    · exact ⟨t, fun h => mixed_atom_cube x B a (fun i hi => pos i (un ▸ mem_union_right G hi)) h t⟩

end Erdos708
