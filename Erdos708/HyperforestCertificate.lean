import Erdos708.HyperforestCompletion
import Erdos708.IndependentCoverage
import Erdos708.CertificateBounds

namespace Erdos708
open Finset
noncomputable section

theorem fractional_hyperforest_certificate (J : Finset ℕ) (P : ℕ → Finset ℕ)
    (K : Finset (Finset ℕ)) (u alpha : ℕ → ℝ)
    (up : ∀ p, 0 ≤ u p ∧ u p ≤ 1) (ap : ∀ j ∈ J, 0 ≤ alpha j)
    (down : ∀ B ∈ K, ∀ D ⊆ B, D ∈ K)
    (F : ∀ S : Finset ℕ, S.Nonempty →
      (∑ j ∈ J, alpha j*max (((S ∩ P j).card:ℝ)-1) 0) ≤ (S.card:ℝ)-1)
    (a : ℕ → Finset ℕ → ℝ)
    (supp : ∀ j ∈ J, ∀ D, a j D ≠ 0 → D.Nonempty ∧ D ∈ K ∧ D ⊆ P j)
    (upper : ∀ j ∈ J, ∀ B ⊆ P j, booleanValue (a j) B ≤ max (B.sum u-1) 0)
    (lower : ∀ j ∈ J, ∀ B ∈ K, B ⊆ P j →
      max (B.sum u-2) 0 ≤ booleanValue (a j) B) :
    let g := fun D => ∑ j ∈ J, alpha j*a j D
    (∀ D, g D ≠ 0 → D.Nonempty ∧ D ∈ K) ∧
    (∀ B, booleanValue g B ≤ max (B.sum u-1) 0) ∧
    (∀ B ∈ K, 0 ≤ booleanValue g B) ∧
    (∀ D, |g D| ≤ (3:ℝ)^D.card) := by
  classical
  intro g
  have eval (B : Finset ℕ) :
      booleanValue g B = ∑ j ∈ J, alpha j*booleanValue (a j) (B ∩ P j) := by
    unfold booleanValue g
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [← mul_sum]
    congr 1
    symm
    refine sum_subset (fun D e => mem_powerset.mpr ((mem_powerset.mp e).trans inter_subset_left)) ?_
    intro D e ne
    by_contra nz
    exact ne (mem_powerset.mpr (subset_inter (mem_powerset.mp e) (supp j hj D nz).2.2))
  have localnorm (j : ℕ) (hj : j ∈ J) (D : Finset ℕ) :
      |a j D| ≤ (3:ℝ)^D.card := by
    by_cases z : a j D = 0
    · rw [z,abs_zero]; positivity
    obtain ⟨_,dk,sub⟩ := supp j hj D z
    apply automatic_certificate_norm (a j) D u 0 (by norm_num) (fun p _ => (up p).2)
    intro E es
    have lo := lower j hj E (down D dk E es) (es.trans sub)
    have hi := upper j hj E (es.trans sub)
    simpa only [zero_add] using And.intro lo hi
  have small (j : ℕ) (hj : j ∈ J) (D : Finset ℕ) (h : D.card ≤ 1) :
      a j D = 0 := by
    by_contra z
    obtain ⟨_,dk,sub⟩ := supp j hj D z
    have load : D.sum u ≤ (D.card:ℝ) := by
      simpa using sum_le_sum (s := D) (fun p _ => (up p).2)
    have card : (D.card:ℝ) ≤ 1 := by exact_mod_cast h
    apply z
    apply low_face_vanishing (a j) D u 0 (fun p _ => (up p).1)
    · linarith only [load,card]
    · intro E es
      have lo := lower j hj E (down D dk E es) (es.trans sub)
      exact ⟨(le_max_right _ _).trans lo,by simpa only [zero_add] using upper j hj E (es.trans sub)⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro D nz
    obtain ⟨j,hj,e⟩ := exists_ne_zero_of_sum_ne_zero nz
    have non : a j D ≠ 0 := fun h => e (by rw [h,mul_zero])
    exact ⟨(supp j hj D non).1,(supp j hj D non).2.1⟩
  · intro B
    rw [eval]
    exact (sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (upper j hj _ inter_subset_right) (ap j hj)).trans
      (fractional_hyperforest_hinge J B P alpha u ap (fun p _ => up p) (fun S _ sn => F S sn))
  · intro B hb
    rw [eval]
    exact sum_nonneg fun j hj => mul_nonneg (ap j hj)
      ((le_max_right _ _).trans (lower j hj _ (down B hb _ inter_subset_left) inter_subset_right))
  · intro D
    by_cases h : D.card ≤ 1
    · have e : g D = 0 := sum_eq_zero fun j hj => by rw [small j hj D h,mul_zero]
      rw [e,abs_zero]
      positivity
    have dn : D.Nonempty := card_pos.mp (by omega)
    obtain ⟨p,hp⟩ := dn
    have rest : (D.erase p).Nonempty := card_pos.mp (by rw [card_erase_of_mem hp]; omega)
    obtain ⟨q,hq⟩ := rest
    have ne : p ≠ q := Ne.symm (mem_erase.mp hq).1
    have hqD : q ∈ D := (mem_erase.mp hq).2
    let T := J.filter (fun j => D ⊆ P j)
    have tc : T.sum alpha ≤ 1 := by
      refine (sum_le_sum_of_subset_of_nonneg (s := T)
        (t := J.filter (fun j => p ∈ P j ∧ q ∈ P j)) ?_ ?_).trans
        (hyperforest_pair_capacity J P alpha p q ne F)
      · intro j hj
        have e := mem_filter.mp hj
        exact mem_filter.mpr ⟨e.1,e.2 hp,e.2 hqD⟩
      · intro j hj _
        exact ap j (mem_filter.mp hj).1
    calc
      |g D| ≤ ∑ j ∈ J, |alpha j*a j D| := abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ J, alpha j*|a j D| := by
        apply sum_congr rfl
        intro j hj
        rw [abs_mul,abs_of_nonneg (ap j hj)]
      _ ≤ ∑ j ∈ T, alpha j*(3:ℝ)^D.card := by
        dsimp only [T]
        rw [sum_filter]
        apply sum_le_sum
        intro j hj
        by_cases sub : D ⊆ P j
        · rw [if_pos sub]
          exact mul_le_mul_of_nonneg_left (localnorm j hj D) (ap j hj)
        · rw [if_neg sub]
          have z : a j D = 0 := by
            by_cases hz : a j D = 0
            · exact hz
            · exact False.elim (sub (supp j hj D hz).2.2)
          simp [z]
      _ = T.sum alpha*(3:ℝ)^D.card := (sum_mul T alpha _).symm
      _ ≤ (3:ℝ)^D.card := by simpa using mul_le_mul_of_nonneg_right tc (by positivity : 0 ≤ (3:ℝ)^D.card)

end
end Erdos708
