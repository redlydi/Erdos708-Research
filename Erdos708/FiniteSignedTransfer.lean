import Erdos708.FiniteCompensation
import Erdos708.LowMomentCompletion
import Erdos708.WeightedFirstMoment
import Erdos708.AnchorFamilies

namespace Erdos708
open Finset

noncomputable section

def sourceSelectionSlack (A J : Finset ℕ) (Z : ℕ → ℝ) : ℝ :=
  (∑ a ∈ A, max (2-Z a) 0) + ∑ a ∈ J \ A, max (Z a-2) 0

variable {ι : Type*}

theorem signed_source_selection_identity (A J I : Finset ℕ) (Z : ℕ → ℝ)
    (sub : A ⊆ J) :
    0 ≤ sourceSelectionSlack A J Z ∧
    objective A I Z - 2*(A.card:ℝ) + sourceSelectionSlack A J Z =
      (∑ a ∈ J, max (Z a-2) 0) - ∑ b ∈ I, max (Z b-1) 0 := by
  unfold sourceSelectionSlack objective
  constructor
  · exact add_nonneg (sum_nonneg fun _ _ => le_max_right _ _) (sum_nonneg fun _ _ => le_max_right _ _)
  · have e : (∑ a ∈ A, Z a) - 2*(A.card:ℝ) + ∑ a ∈ A, max (2-Z a) 0 =
        ∑ a ∈ A, max (Z a-2) 0 := by
      have s : (∑ a ∈ A, (Z a-2)) = (∑ a ∈ A, Z a)-2*(A.card:ℝ) := by
        rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm]
      rw [← s,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      simp only [max_def]
      split_ifs <;> linarith
    have h := sum_sdiff (f := fun i => max (Z i-2) 0) sub
    linarith only [e,h]

theorem signed_one_sided_count_transfer (D : Finset ι) (a J I : ι → ℝ)
    (count : ∀ d ∈ D, 0 ≤ I d-J d ∧ I d-J d ≤ 1) :
    (∑ d ∈ D, a d*J d) - (∑ d ∈ D, a d*I d) ≤
      (∑ d ∈ D, max (-a d) 0) ∧
    (∑ d ∈ D, max (-a d) 0) ≤ ∑ d ∈ D, |a d| := by
  constructor
  · rw [← sum_sub_distrib]
    apply sum_le_sum
    intro d hd
    obtain ⟨lo,hi⟩ := count d hd
    by_cases p : 0 ≤ a d
    · rw [max_eq_right (neg_nonpos.mpr p)]
      nlinarith only [mul_nonneg p lo]
    · have q : 0 ≤ -a d := neg_nonneg.mpr (le_of_not_ge p)
      rw [max_eq_left q]
      nlinarith only [mul_le_mul_of_nonneg_left hi q]
  · apply sum_le_sum
    intro d _
    exact max_le (neg_le_abs _) (abs_nonneg _)

theorem signed_band_transfer_finite (A J I : Finset ℕ) (Z Y Hminus Hplus : ℕ → ℝ)
    (T E : ℝ) (sub : A ⊆ J)
    (low : ∀ a ∈ J, Hminus a ≤ max (Y a-1) 0)
    (high : ∀ a ∈ J, max (Y a-1) 0 ≤ Hplus a)
    (target : ∀ b ∈ I, Hminus b ≤ max (Z b-1) 0)
    (width : (∑ a ∈ J, (Hplus a-Hminus a)) ≤ T)
    (transfer : J.sum Hminus ≤ I.sum Hminus+E) :
    objective A I Z-2*(A.card:ℝ)+sourceSelectionSlack A J Z ≤
      (∑ a ∈ J, (max (Z a-2) 0-max (Y a-1) 0))+T+E := by
  have e := (signed_source_selection_identity A J I Z sub).2
  have h : (∑ a ∈ J, max (Y a-1) 0) ≤ J.sum Hplus := sum_le_sum high
  have b : I.sum Hminus ≤ ∑ i ∈ I, max (Z i-1) 0 := sum_le_sum target
  have wd : J.sum Hplus - J.sum Hminus ≤ T := by
    simpa only [sum_sub_distrib] using width
  have eq : (∑ a ∈ J, (max (Z a-2) 0-max (Y a-1) 0)) =
      (∑ a ∈ J, max (Z a-2) 0)-(∑ a ∈ J, max (Y a-1) 0) := by
    exact sum_sub_distrib
  rw [eq]
  linarith only [e,h,b,wd,transfer]

theorem signed_band_hinge_gap (Y V r D : ℝ) (vp : 0 ≤ V)
    (rp : 0 ≤ r) (ru : r ≤ 1)
    (heavy : 0 < D → r ≤ max (Y-1) 0) :
    (V ≤ 1 → max (Y+V-2) 0-max (Y-1) 0 =
      -min (1-V) (max (Y-1) 0)) ∧
    max (Y+V-2) 0-max (Y-1) 0 ≤
      max (V-1) 0-r*(if 0 < D then max (1-V) 0 else 0) := by
  have small (h : V ≤ 1) : max (Y+V-2) 0-max (Y-1) 0 =
      -min (1-V) (max (Y-1) 0) := by
    simp only [max_def,min_def]
    split_ifs <;> linarith
  refine ⟨small,?_⟩
  by_cases h : V ≤ 1
  · rw [small h,max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    by_cases d : 0 < D
    · rw [if_pos d,zero_sub]
      have a := mul_le_mul_of_nonneg_right ru (sub_nonneg.mpr h)
      have b := mul_le_mul_of_nonneg_left (show 1-V ≤ 1 by linarith) rp
      have l : r*(1-V) ≤ min (1-V) (max (Y-1) 0) := le_min (by simpa using a)
        ((by simpa using b : r*(1-V) ≤ r).trans (heavy d))
      linarith
    · rw [if_neg d,mul_zero,sub_zero]
      exact neg_nonpos.mpr (le_min (sub_nonneg.mpr h) (le_max_right _ _))
  · have hv : 1 ≤ V := le_of_not_ge h
    rw [max_eq_left (show 0 ≤ V-1 by linarith),
      max_eq_right (show 1-V ≤ 0 by linarith)]
    have hn : (if 0 < D then (0:ℝ) else 0) = 0 := by split_ifs <;> rfl
    rw [hn,mul_zero,sub_zero]
    simp only [max_def]
    split_ifs <;> linarith

theorem signed_band_moment_reserve (S : Finset ι) (p V D : ι → ℝ)
    (pos : ∀ i ∈ S, 0 ≤ p i) (dp : ∀ i ∈ S, 0 ≤ D i)
    (vp : ∀ i ∈ S, 0 ≤ V i)
    (cs : (∑ i ∈ S, p i*D i*max (1-V i) 0)^2 ≤
      (∑ i ∈ S, p i*(D i)^2*max (1-V i) 0)*
      (∑ i ∈ S, p i*(if 0 < D i then max (1-V i) 0 else 0))) :
    let A := ∑ i ∈ S, p i*D i
    let B := ∑ i ∈ S, p i*D i*V i
    let C := ∑ i ∈ S, p i*(D i)^2
    (max (A-B) 0)^2/C ≤ ∑ i ∈ S, p i*(if 0 < D i then max (1-V i) 0 else 0) := by
  intro A B C
  let H := ∑ i ∈ S, p i*(if 0 < D i then max (1-V i) 0 else 0)
  let Z := ∑ i ∈ S, p i*D i*max (1-V i) 0
  have hp : 0 ≤ H := sum_nonneg fun i hi => mul_nonneg (pos i hi) (by split_ifs <;> positivity)
  have zp : 0 ≤ Z := sum_nonneg fun i hi =>
    mul_nonneg (mul_nonneg (pos i hi) (dp i hi)) (le_max_right _ _)
  have cp : 0 ≤ C := sum_nonneg fun i hi => mul_nonneg (pos i hi) (sq_nonneg _)
  have h : A-B ≤ Z := by
    dsimp [A,B,Z]
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro i hi
    have e := mul_le_mul_of_nonneg_left (le_max_left (1-V i) 0)
      (mul_nonneg (pos i hi) (dp i hi))
    nlinarith only [e]
  have m : max (A-B) 0 ≤ Z := max_le h zp
  have b : (∑ i ∈ S, p i*(D i)^2*max (1-V i) 0) ≤ C := by
    apply sum_le_sum
    intro i hi
    have a : max (1-V i) 0 ≤ 1 := max_le (by linarith [vp i hi]) zero_le_one
    nlinarith only [mul_le_mul_of_nonneg_left a (mul_nonneg (pos i hi) (sq_nonneg (D i)))]
  have z := pow_le_pow_left₀ (le_max_right (A-B) 0) m 2
  by_cases cz : C = 0
  · rw [cz,div_zero]
    exact hp
  · apply (div_le_iff₀ (lt_of_le_of_ne cp (Ne.symm cz))).mpr
    have q := z.trans (cs.trans (mul_le_mul_of_nonneg_right b hp))
    simpa only [H,mul_comm C] using q

theorem overlap_hinge_union (B C : Finset ℕ) (w : ℕ → ℝ)
    (pos : ∀ i ∈ B ∪ C, 0 ≤ w i) :
    max (B.sum w-1) 0 + max (C.sum w-1) 0 -
      max ((B ∩ C).sum w-1) 0 ≤ max ((B ∪ C).sum w-1) 0 := by
  let D := C \ B
  have dis : Disjoint B D := disjoint_sdiff
  have e : B ∪ D = B ∪ C := by
    ext i
    simp only [D,mem_union,mem_sdiff]
    tauto
  have u : (B ∪ C).sum w = B.sum w+D.sum w := by rw [← e,sum_union dis]
  have diff : C \ (B ∩ C) = D := by
    ext i
    simp only [D,mem_sdiff,mem_inter]
    tauto
  have c := sum_sdiff (f := w) (inter_subset_right : B ∩ C ⊆ C)
  rw [diff] at c
  have a : (B ∩ C).sum w ≤ B.sum w :=
    sum_le_sum_of_subset_of_nonneg inter_subset_left (fun i hi _ => pos i (mem_union_left _ hi))
  have nn : 0 ≤ D.sum w := sum_nonneg fun i hi => pos i (mem_union_right _ (mem_sdiff.mp hi).1)
  have h := forest_hinge_increment ((B ∩ C).sum w) (B.sum w) (D.sum w) a nn
  rw [u]
  rw [show (B ∩ C).sum w+D.sum w=C.sum w by linarith] at h
  linarith only [h]

theorem overlap_tax_from_union (W pUnion pDiscard pair expensive : ℝ)
    (u : pUnion ≤ min W 1) (p : 0 ≤ pDiscard)
    (bonferroni : W-pUnion ≤ pair) (discard : pDiscard ≤ expensive+pair) :
    max (W-1) 0 ≤ W-pUnion+pDiscard ∧
    W-pUnion+pDiscard ≤ expensive+2*pair := by
  have a := u.trans (min_le_left W 1)
  have b := u.trans (min_le_right W 1)
  refine ⟨max_le (by linarith only [b,p]) (by linarith only [a,p]),?_⟩
  linarith only [bonferroni,discard]

theorem canonical_fractional_variance_bound (M : ℕ) (P : Finset ℕ) (w : ℕ → ℝ)
    (mp : 0 < M) (pp : ∀ p ∈ P, 0 < p)
    (prices : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) :
    (∑ a ∈ window 0 M, (1/2:ℝ)*(∑ p ∈ P, if p ∣ a then w p*(1-w p) else 0)) ≤
      (M:ℝ)/2*(∑ p ∈ P, w p*(1-w p)/(p:ℝ)) := by
  rw [← mul_sum,sum_comm,mul_sum,mul_sum]
  apply sum_le_sum
  intro p hp
  have v := mul_nonneg (prices p hp).1 (sub_nonneg.mpr (prices p hp).2)
  have e : (∑ a ∈ window 0 M, if p ∣ a then w p*(1-w p) else 0) =
      (∑ a ∈ window 0 M, if p ∣ a then (1:ℝ) else 0)*(w p*(1-w p)) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro a ha
    split_ifs <;> ring
  have h := (canonical_multiple_density M p mp (pp p hp)).2
  have m : (0:ℝ) < M := by exact_mod_cast mp
  have b := (div_le_iff₀ m).mp h
  rw [e]
  have count : (∑ a ∈ window 0 M, if p ∣ a then (1:ℝ) else 0) = (countLevel (window 0 M) p:ℝ) := by
    simp [countLevel]
  rw [count]
  have q := mul_le_mul_of_nonneg_right b v
  calc
    _ ≤ (1/2:ℝ)*(1/(p:ℝ)*M*(w p*(1-w p))) :=
      mul_le_mul_of_nonneg_left q (by norm_num)
    _ = _ := by ring

theorem fractional_variance_inverse (M n ρ ε Φ v e : ℝ)
    (mp : 0 < M) (ep : 0 ≤ ε) (density : ρ*M ≤ n)
    (witness : (2+ε)*n ≤ Φ) (bound : Φ ≤ 2*n+M*v/2+e)
    (error : e ≤ ε*n/2) :
    ε*ρ ≤ v := by
  have a := mul_le_mul_of_nonneg_left density ep
  by_contra! h
  have b := mul_lt_mul_of_pos_right h mp
  nlinarith only [a,b,witness,bound,error]

end

end Erdos708
