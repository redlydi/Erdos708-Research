import Erdos708.Stage4Arithmetic
import Erdos708.SignedReserveCompletion

namespace Erdos708
open Finset

noncomputable section

def rankThreeKernel (k : ℕ) : ℝ :=
  1-(k:ℝ)+(k:ℝ)*((k:ℝ)-1)/2

def rankThreeCount (P : Finset ℕ) (q M : ℕ) (w : ℕ → ℝ) (u : ℝ) : ℕ :=
  (P.filter (fun p => p < q ∧ p^2*q ≤ M ∧ u < w p)).card

def rankThreeCut (P : Finset ℕ) (q M : ℕ) (w : ℕ → ℝ) (u : ℝ) : ℝ :=
  if 0 ≤ u then rankThreeKernel (rankThreeCount P q M w u) else 0

private theorem rank_kernel_nonneg (k : ℕ) : 0 ≤ rankThreeKernel k := by
  by_cases h : k ≤ 1
  · have h' : k = 0 ∨ k = 1 := by omega
    rcases h' with rfl|rfl <;> norm_num [rankThreeKernel]
  · have h' : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    unfold rankThreeKernel
    nlinarith only [mul_nonneg (show 0 ≤ (k:ℝ)-1 by linarith)
      (show 0 ≤ (k:ℝ)-2 by linarith)]

private theorem rank_kernel_at_most_two (k : ℕ) (h : k ≤ 2) :
    rankThreeKernel k ≤ 1 := by
  have hc : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hc with rfl|rfl|rfl <;> norm_num [rankThreeKernel]

theorem rank_three_target_indicator (P : Finset ℕ) (q M : ℕ)
    (w : ℕ → ℝ) (u : ℝ) (wp : ∀ p ∈ P, 0 ≤ w p) :
    (if P.sum w < u then (1:ℝ) else 0) ≤ rankThreeCut P q M w u := by
  classical
  unfold rankThreeCut
  by_cases up : 0 ≤ u
  · rw [if_pos up]
    by_cases h : P.sum w < u
    · rw [if_pos h]
      have empty : P.filter (fun p => p < q ∧ p^2*q ≤ M ∧ u < w p) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        have hp' := mem_filter.mp hp
        have le : w p ≤ P.sum w := single_le_sum (fun j hj => wp j hj) hp'.1
        linarith [hp'.2.2.2]
      simp [rankThreeCount,empty,rankThreeKernel]
    · rw [if_neg h]
      exact rank_kernel_nonneg _
  · rw [if_neg up,if_neg (show ¬ P.sum w < u by
      have hp : 0 ≤ P.sum w := sum_nonneg wp
      linarith)]

theorem rank_three_canonical_indicator (P : Finset ℕ) (q M : ℕ)
    (w : ℕ → ℝ) (u : ℝ) (rank : P.card ≤ 2)
    (wp : ∀ p ∈ P, w p ≤ 1)
    (before : ∀ p ∈ P, p < q)
    (budget : ∀ p ∈ P, ∀ r ∈ P, p < r → p*r*q ≤ M) :
    rankThreeCut P q M w u ≤ (if P.sum w ≤ u+1 then (1:ℝ) else 0) := by
  classical
  unfold rankThreeCut
  by_cases up : 0 ≤ u
  · rw [if_pos up]
    have le : rankThreeCount P q M w u ≤ 2 :=
      (card_le_card (filter_subset _ _)).trans rank
    by_cases h : P.sum w ≤ u+1
    · rw [if_pos h]
      exact rank_kernel_at_most_two _ le
    · rw [if_neg h]
      have total : P.sum w ≤ (P.card:ℝ) := by
        calc
          P.sum w ≤ ∑ _p ∈ P, (1:ℝ) := sum_le_sum wp
          _ = _ := by simp
      have two : P.card = 2 := by
        by_contra no
        have small : P.card ≤ 1 := by omega
        have small' : (P.card:ℝ) ≤ 1 := by exact_mod_cast small
        linarith
      obtain ⟨p,r,ne,eq⟩ := card_eq_two.mp two
      have hp : p ∈ P := by rw [eq]; simp
      have hr : r ∈ P := by rw [eq]; simp
      have sum_eq : P.sum w = w p+w r := by rw [eq]; simp [ne]
      have hpw : u < w p := by linarith [wp r hr]
      have hrw : u < w r := by linarith [wp p hp]
      have witness : ∃ a ∈ P, a < q ∧ a^2*q ≤ M ∧ u < w a := by
        rcases lt_or_gt_of_ne ne with lt|gt
        · refine ⟨p,hp,before p hp,?_,hpw⟩
          calc
            p^2*q = p*p*q := by rw [pow_two]
            _ ≤ p*r*q := Nat.mul_le_mul_right q (Nat.mul_le_mul_left p lt.le)
            _ ≤ M := budget p hp r hr lt
        · refine ⟨r,hr,before r hr,?_,hrw⟩
          calc
            r^2*q = r*r*q := by rw [pow_two]
            _ ≤ r*p*q := Nat.mul_le_mul_right q (Nat.mul_le_mul_left r gt.le)
            _ ≤ M := budget r hr p hp gt
      obtain ⟨a,ha,hcond⟩ := witness
      have pos : 0 < rankThreeCount P q M w u :=
        card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hcond⟩⟩
      have hk : rankThreeCount P q M w u = 1 ∨ rankThreeCount P q M w u = 2 := by omega
      rcases hk with hk|hk <;> rw [hk] <;> norm_num [rankThreeKernel]
  · rw [if_neg up]
    split_ifs <;> norm_num

theorem rank_three_four_label_obstruction :
    (11*13*17*19:ℕ) = 46189 ∧
    (17:ℕ)^2*19 ≤ 46189 ∧
    rankThreeKernel 0 = 1 ∧ rankThreeKernel 3 = 1 ∧
    (3:ℝ)/2+rankThreeKernel 0/2+rankThreeKernel 3/2 >
      min ((1:ℝ)/2+1/2+1/2+1) 2 := by
  norm_num [rankThreeKernel]

theorem gap_removal_euler_loss {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (a : ι → ℝ)
    (h : ∀ i ∈ S, 0 ≤ a i ∧ a i ≤ 1) :
    1-S.sum a ≤ ∏ i ∈ S, (1-a i) ∧ (∏ i ∈ S, (1-a i)) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have wi := h i (mem_insert_self ..)
    have hs := ih (fun j hj => h j (mem_insert_of_mem hj))
    have sp : 0 ≤ S.sum a := sum_nonneg fun j hj => (h j (mem_insert_of_mem hj)).1
    rw [prod_insert hi,sum_insert hi]
    constructor
    · calc
        1-(a i+S.sum a) ≤ (1-a i)*(1-S.sum a) := by
          nlinarith only [mul_nonneg wi.1 sp]
        _ ≤ _ := mul_le_mul_of_nonneg_left hs.1 (sub_nonneg.mpr wi.2)
    · calc
        (1-a i)*(∏ j ∈ S, (1-a j)) ≤ (1-a i)*1 :=
          mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr wi.2)
        _ ≤ 1 := by linarith only [wi.1]

theorem fixed_gap_constant_offset (A I : Finset ℕ) (H : ℕ → ℝ)
    (C : ℝ) (hc : C < 1) :
    objective A I (fun b => C+H b) =
      C*(A.card:ℝ)+(1-C)*objective A I (fun b => H b/(1-C)) := by
  have d : 0 < 1-C := by linarith
  have point (b : ℕ) :
      max (C+H b-1) 0 = (1-C)*max (H b/(1-C)-1) 0 := by
    have eq : (1-C)*(H b/(1-C)-1) = C+H b-1 := by
      field_simp [ne_of_gt d]
      <;> ring
    by_cases h : H b/(1-C)-1 ≤ 0
    · rw [max_eq_right h,mul_zero,max_eq_right]
      rw [← eq]
      exact mul_nonpos_of_nonneg_of_nonpos d.le h
    · have hp : 0 ≤ H b/(1-C)-1 := le_of_lt (lt_of_not_ge h)
      rw [max_eq_left hp,eq,max_eq_left]
      rw [← eq]
      exact mul_nonneg d.le hp
  have load (b : ℕ) : C+H b = C+(1-C)*(H b/(1-C)) := by
    field_simp [ne_of_gt d]
    <;> ring
  unfold objective
  rw [sum_congr rfl (fun b _ => load b),sum_add_distrib,← mul_sum,
    sum_congr rfl (fun b _ => point b),← mul_sum]
  simp only [sum_const,nsmul_eq_mul]
  ring

theorem fixed_gap_saturated_offset (A I : Finset ℕ) (H : ℕ → ℝ)
    (C : ℝ) (hc : 1 ≤ C) (size : A.card ≤ I.card)
    (pos : ∀ b ∈ I, 0 ≤ H b) (dom : A.sum H ≤ I.sum H) :
    objective A I (fun b => C+H b) ≤ (A.card:ℝ) := by
  have eq (b : ℕ) (hb : b ∈ I) : max (C+H b-1) 0 = C-1+H b := by
    rw [max_eq_left (show 0 ≤ C+H b-1 by linarith [pos b hb])]
    ring
  have sz : (A.card:ℝ) ≤ I.card := by exact_mod_cast size
  have e := mul_le_mul_of_nonneg_left sz (show 0 ≤ C-1 by linarith)
  unfold objective
  rw [sum_add_distrib,sum_congr rfl eq,sum_add_distrib]
  simp only [sum_const,nsmul_eq_mul]
  nlinarith only [dom,e]

theorem fixed_gap_second_maximum_split (s W z : ℝ) :
    max (s+W-2) 0 ≤ max (s+z-1) 0+max (W-z-1) 0 := by
  apply max_le
  · have h1 := le_max_left (s+z-1) (0:ℝ)
    have h2 := le_max_left (W-z-1) (0:ℝ)
    linarith
  · exact add_nonneg (le_max_right _ _) (le_max_right _ _)

theorem stage4_aggregate_hinge_reserve (J : Finset ℕ)
    (Y V D : ℕ → ℝ) (r : ℝ) (rp : 0 ≤ r) (ru : r ≤ 1)
    (vp : ∀ b ∈ J, 0 ≤ V b) (dp : ∀ b ∈ J, 0 ≤ D b)
    (heavy : ∀ b ∈ J, 0 < D b → r ≤ max (Y b-1) 0) :
    (∑ b ∈ J, (max (Y b+V b-2) 0-max (Y b-1) 0)) ≤
      (∑ b ∈ J, max (V b-1) 0) -
        r*(max (J.sum D-∑ b ∈ J, D b*V b) 0)^2/(∑ b ∈ J, (D b)^2) := by
  classical
  have point := sum_le_sum (s := J) (fun b hb =>
    (signed_band_hinge_gap (Y b) (V b) r (D b) (vp b hb) rp ru (heavy b hb)).2)
  rw [sum_sub_distrib,← mul_sum] at point
  have reserve := signed_band_moment_reserve_unconditional J (fun _ => 1) V D
    (fun _ _ => zero_le_one) dp vp
  dsimp only at reserve
  simp only [one_mul] at reserve
  have paid := mul_le_mul_of_nonneg_left reserve rp
  calc
    _ ≤ _ := point
    _ ≤ _ := by
      rw [mul_div_assoc]
      linarith only [paid]

end

end Erdos708
