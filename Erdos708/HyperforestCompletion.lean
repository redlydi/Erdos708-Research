import Erdos708.GlobalGluing
import Erdos708.ArithmeticMoments

namespace Erdos708
open Finset
noncomputable section

theorem fractional_hyperforest_hinge (J B : Finset ℕ) (P : ℕ → Finset ℕ)
    (a u : ℕ → ℝ) (ap : ∀ j ∈ J, 0 ≤ a j)
    (up : ∀ p ∈ B, 0 ≤ u p ∧ u p ≤ 1)
    (F : ∀ S ⊆ B, S.Nonempty →
      (∑ j ∈ J, a j*max (((S ∩ P j).card:ℝ)-1) 0) ≤ (S.card:ℝ)-1) :
    (∑ j ∈ J, a j*max ((B ∩ P j).sum u-1) 0) ≤ max (B.sum u-1) 0 := by
  classical
  by_cases h : B.sum u ≤ 1
  · have z (j : ℕ) (hj : j ∈ J) : max ((B ∩ P j).sum u-1) 0 = 0 := by
      apply max_eq_right
      have e := sum_le_sum_of_subset_of_nonneg (s := B ∩ P j) (t := B)
        inter_subset_left (fun p hp _ => (up p hp).1)
      linarith
    simp only [max_eq_right (sub_nonpos.mpr h)]
    exact le_of_eq (sum_eq_zero (fun j hj => by rw [z j hj,mul_zero]))
  · have mass : 1 ≤ B.sum u := (lt_of_not_ge h).le
    let K := J.filter (fun j => 1 < (B ∩ P j).sum u)
    let c := fun p => ∑ j ∈ K, if p ∈ P j then a j else 0
    have ex (S : Finset ℕ) (v : ℕ → ℝ) :
        (∑ j ∈ K, a j*((S ∩ P j).sum v)) = ∑ p ∈ S, v p*c p := by
      have eq (j : ℕ) : (S ∩ P j).sum v = ∑ p ∈ S, if p ∈ P j then v p else 0 := by
        rw [← sum_filter,filter_mem_eq_inter]
      simp_rw [eq,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro p hp
      dsimp only [c]
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      by_cases t : p ∈ P j <;> simp [t,mul_comm]
    have binary (S : Finset ℕ) (sb : S ⊆ B) (sn : S.Nonempty) :
        (∑ p ∈ S, (c p-1)) ≤ K.sum a-1 := by
      have lo : (∑ j ∈ K, a j*(((S ∩ P j).card:ℝ)-1)) ≤
          ∑ j ∈ K, a j*max (((S ∩ P j).card:ℝ)-1) 0 :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (le_max_left _ _) (ap j (mem_filter.mp hj).1)
      have mid : (∑ j ∈ K, a j*max (((S ∩ P j).card:ℝ)-1) 0) ≤
          ∑ j ∈ J, a j*max (((S ∩ P j).card:ℝ)-1) 0 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j hj _ =>
          mul_nonneg (ap j hj) (le_max_right _ _))
      have bnd := lo.trans (mid.trans (F S sb sn))
      have e := ex S (fun _ => (1:ℝ))
      simp only [sum_const,nsmul_eq_mul,mul_one,one_mul] at e
      simp_rw [mul_sub,mul_one] at bnd
      rw [sum_sub_distrib] at bnd
      rw [sum_sub_distrib]
      simp only [sum_const,nsmul_eq_mul,mul_one]
      linarith only [e,bnd]
    let S := B.filter (fun p => 0 < c p-1)
    have weighted : (∑ p ∈ B, u p*(c p-1)) ≤ K.sum a-1 := by
      by_cases sn : S.Nonempty
      · refine le_trans ?_ (binary S (filter_subset _ _) sn)
        dsimp only [S]
        rw [sum_filter]
        apply sum_le_sum
        intro p hp
        by_cases t : 0 < c p-1
        · rw [if_pos t]
          nlinarith only [mul_nonneg (sub_nonneg.mpr (up p hp).2) t.le]
        · rw [if_neg t]
          exact mul_nonpos_of_nonneg_of_nonpos (up p hp).1 (le_of_not_gt t)
      · have bn : B.Nonempty := by
          by_contra e
          have be : B = ∅ := by
            by_contra ne
            exact e (nonempty_iff_ne_empty.mpr ne)
          norm_num [be] at mass
        let T := B.image (fun p => c p-1)
        have tn : T.Nonempty := bn.image _
        let m := T.max' tn
        have hm : m ∈ T := max'_mem _ _
        obtain ⟨p,hp,ep⟩ := mem_image.mp hm
        change c p-1 = m at ep
        have non : m ≤ 0 := by
          apply le_of_not_gt
          intro mt
          apply sn
          refine ⟨p,mem_filter.mpr ⟨hp,?_⟩⟩
          linarith only [ep,mt]
        have all (r : ℕ) (hr : r ∈ B) : c r-1 ≤ m := by
          have rt : c r-1 ∈ T := mem_image_of_mem (fun p => c p-1) hr
          exact le_max' T (c r-1) rt
        have first : (∑ p ∈ B, u p*(c p-1)) ≤ (B.sum u)*m := by
          rw [sum_mul]
          exact sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (all r hr) (up r hr).1
        have sec : (B.sum u)*m ≤ m := by
          nlinarith only [mul_nonneg (sub_nonneg.mpr mass) (neg_nonneg.mpr non)]
        have last := binary {p} (singleton_subset_iff.mpr hp) (singleton_nonempty _)
        simp only [sum_singleton] at last
        exact first.trans (sec.trans (by linarith only [last,ep]))
    have lhs : (∑ j ∈ J, a j*max ((B ∩ P j).sum u-1) 0) =
        ∑ j ∈ K, a j*((B ∩ P j).sum u-1) := by
      dsimp only [K]
      rw [sum_filter]
      apply sum_congr rfl
      intro j hj
      by_cases t : 1 < (B ∩ P j).sum u
      · rw [if_pos t,max_eq_left (sub_nonneg.mpr t.le)]
      · rw [if_neg t,max_eq_right (sub_nonpos.mpr (le_of_not_gt t)),mul_zero]
    have e : (∑ p ∈ B, u p*(c p-1)) = (∑ p ∈ B, u p*c p)-B.sum u := by
      simp only [mul_sub,mul_one,sum_sub_distrib]
    rw [lhs,max_eq_left (sub_nonneg.mpr mass)]
    simp_rw [mul_sub,mul_one]
    rw [sum_sub_distrib,ex B u]
    linarith only [weighted,e]

theorem fractional_hyperforest_iff (J B : Finset ℕ) (P : ℕ → Finset ℕ)
    (a : ℕ → ℝ) (ap : ∀ j ∈ J, 0 ≤ a j) :
    (∀ S ⊆ B, S.Nonempty →
      (∑ j ∈ J, a j*max (((S ∩ P j).card:ℝ)-1) 0) ≤ (S.card:ℝ)-1) ↔
    (∀ T ⊆ B, ∀ u : ℕ → ℝ, (∀ p ∈ T, 0 ≤ u p ∧ u p ≤ 1) →
      (∑ j ∈ J, a j*max ((T ∩ P j).sum u-1) 0) ≤ max (T.sum u-1) 0) := by
  constructor
  · intro F T tb u up
    exact fractional_hyperforest_hinge J T P a u ap up
      (fun S st sn => F S (st.trans tb) sn)
  · intro h S sb sn
    have e := h S sb (fun _ => (1:ℝ)) (fun _ _ => ⟨zero_le_one,le_rfl⟩)
    simp only [sum_const,nsmul_eq_mul,mul_one] at e
    have pos : (1:ℝ) ≤ S.card := by exact_mod_cast card_pos.mpr sn
    rwa [max_eq_left (sub_nonneg.mpr pos)] at e

end
end Erdos708
