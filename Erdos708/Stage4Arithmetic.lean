import Erdos708.Stage4Sandwich
import Erdos708.FiniteSignedTransfer

namespace Erdos708
open Finset

noncomputable section

def stage4Coefficient (f : Finset ℕ → ℝ) (k : ℕ) (D : Finset ℕ) : ℝ :=
  if D.card < k then maskDelta f D else
    if D.card = k then -stage4Down f k D else 0

theorem stage4_lower_prime_polynomial (P : Finset ℕ)
    (primes : ∀ p ∈ P, p.Prime) (f : Finset ℕ → ℝ) (k b : ℕ) :
    stage4Lower f k (P.filter (· ∣ b)) =
      ∑ D ∈ P.powerset, if D.prod id ∣ b then stage4Coefficient f k D else 0 := by
  classical
  rw [← sum_filter]
  have masks : P.powerset.filter (fun D => D.prod id ∣ b) =
      (P.filter (· ∣ b)).powerset := by
    ext D
    simp only [mem_filter,mem_powerset]
    constructor
    · rintro ⟨sub,dv⟩ p hp
      exact mem_filter.mpr ⟨sub hp,(dvd_prod_of_mem id hp).trans dv⟩
    · intro sub
      have h : D ⊆ P := sub.trans (filter_subset _ _)
      exact ⟨h,prod_primes_dvd b (s := D)
        (fun p hp => (primes p (h hp)).prime)
        (fun p hp => (mem_filter.mp (sub hp)).2)⟩
  rw [masks]
  let B := P.filter (· ∣ b)
  change stage4Lower f k B = _
  unfold stage4Lower stage4Trunc
  have eq : B.powersetCard k = B.powerset.filter (fun D => D.card = k) := by
    ext D
    simp only [mem_powersetCard,mem_filter,mem_powerset]
  rw [eq,sum_filter,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro D _
  by_cases h : D.card < k
  · simp [stage4Coefficient,h,ne_of_lt h]
  · by_cases z : D.card = k <;> simp [stage4Coefficient,h,z]

theorem stage4_canonical_width (P : Finset ℕ)
    (primes : ∀ p ∈ P, p.Prime) (f : Finset ℕ → ℝ) (k M : ℕ) (mp : 0 < M) :
    (∑ b ∈ window 0 M, (stage4Upper f k (P.filter (· ∣ b))-
      stage4Lower f k (P.filter (· ∣ b)))) ≤
      (M:ℝ)*(∑ D ∈ P.powersetCard k,
        (stage4Down f k D+stage4Up f k D)/(D.prod id:ℕ)) := by
  classical
  let c := fun D => stage4Down f k D+stage4Up f k D
  have cp (D : Finset ℕ) : 0 ≤ c D := by
    dsimp [c,stage4Down,stage4Up]
    exact add_nonneg (sum_nonneg fun S _ => le_max_right _ _) 
      (add_nonneg (Nat.cast_nonneg k) (sum_nonneg fun S _ => le_max_right _ _))
  have rep (b : ℕ) :
      stage4Upper f k (P.filter (· ∣ b))-stage4Lower f k (P.filter (· ∣ b)) =
        ∑ D ∈ P.powersetCard k, if D.prod id ∣ b then c D else 0 := by
    rw [← sum_filter]
    have masks : (P.powersetCard k).filter (fun D => D.prod id ∣ b) =
        (P.filter (· ∣ b)).powersetCard k := by
      ext D
      simp only [mem_filter,mem_powersetCard]
      constructor
      · rintro ⟨⟨sub,card⟩,dv⟩
        exact ⟨fun p hp => mem_filter.mpr ⟨sub hp,(dvd_prod_of_mem id hp).trans dv⟩,card⟩
      · rintro ⟨sub,card⟩
        have h : D ⊆ P := sub.trans (filter_subset _ _)
        exact ⟨⟨h,card⟩,prod_primes_dvd b (s := D)
          (fun p hp => (primes p (h hp)).prime)
          (fun p hp => (mem_filter.mp (sub hp)).2)⟩
    rw [masks]
    unfold stage4Upper stage4Lower
    dsimp [c]
    rw [sum_add_distrib]
    ring
  calc
    _ = ∑ D ∈ P.powersetCard k, c D*(countLevel (window 0 M) (D.prod id):ℝ) := by
      rw [sum_congr rfl (fun b _ => rep b),sum_comm]
      apply sum_congr rfl
      intro D _
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_comm _ _
    _ ≤ ∑ D ∈ P.powersetCard k, c D*((M:ℝ)/(D.prod id:ℕ)) := by
      apply sum_le_sum
      intro D hd
      have pp : 0 < D.prod id := prod_pos fun p hp => (primes p ((mem_powersetCard.mp hd).1 hp)).pos
      have q := (canonical_multiple_density M (D.prod id) mp pp).2
      have m : (0:ℝ) < M := by exact_mod_cast mp
      have h := (div_le_iff₀ m).mp q
      apply mul_le_mul_of_nonneg_left _ (cp D)
      simpa only [div_eq_mul_inv,mul_comm,mul_one,one_mul] using h
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro D _
      dsimp [c]
      ring

theorem stage4_arithmetic_band_transfer (s M k : ℕ) (A P : Finset ℕ)
    (w Z : ℕ → ℝ) (mp : 0 < M) (kp : 0 < k)
    (sub : A ⊆ window 0 M) (primes : ∀ p ∈ P, p.Prime)
    (prices : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1)
    (dom : ∀ b ∈ window s M, (P.filter (· ∣ b)).sum w ≤ Z b) :
    let f := fun B : Finset ℕ => max (B.sum w-1) 0
    let Y := fun b : ℕ => (P.filter (· ∣ b)).sum w
    let T := ∑ D ∈ P.powersetCard k, (stage4Down f k D+stage4Up f k D)/(D.prod id:ℕ)
    let E := ∑ D ∈ P.powerset, |stage4Coefficient f k D|
    objective A (window s M) Z-2*(A.card:ℝ)+sourceSelectionSlack A (window 0 M) Z ≤
      (∑ b ∈ window 0 M, (max (Z b-2) 0-max (Y b-1) 0))+(M:ℝ)*T+E := by
  classical
  intro f Y T E
  let Hm := fun b => stage4Lower f k (P.filter (· ∣ b))
  let Hp := fun b => stage4Upper f k (P.filter (· ∣ b))
  have bound (b : ℕ) :
      Hm b ≤ max (Y b-1) 0 ∧ max (Y b-1) 0 ≤ Hp b := by
    have h := stage4_hinge_sandwich (P.filter (· ∣ b)) w k kp
      (fun p hp => prices p (mem_filter.mp hp).1)
    exact ⟨h.1,h.2.1⟩
  have target (b : ℕ) (hb : b ∈ window s M) : Hm b ≤ max (Z b-1) 0 :=
    (bound b).1.trans (max_le_max (sub_le_sub_right (dom b hb) 1) le_rfl)
  have width := stage4_canonical_width P primes f k M mp
  have sums (W : Finset ℕ) :
      W.sum Hm = ∑ D ∈ P.powerset,
        stage4Coefficient f k D*(countLevel W (D.prod id):ℝ) := by
    have rep (b : ℕ) (hb : b ∈ W) : Hm b =
        ∑ D ∈ P.powerset, if D.prod id ∣ b then stage4Coefficient f k D else 0 :=
      stage4_lower_prime_polynomial P primes f k b
    rw [sum_congr rfl rep,sum_comm]
    apply sum_congr rfl
    intro D _
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_comm _ _
  have counts (D : Finset ℕ) (hd : D ∈ P.powerset) :
      0 ≤ (countLevel (window s M) (D.prod id):ℝ)-
        (countLevel (window 0 M) (D.prod id):ℝ) ∧
      (countLevel (window s M) (D.prod id):ℝ)-
        (countLevel (window 0 M) (D.prod id):ℝ) ≤ 1 := by
    have pp : 0 < D.prod id := prod_pos fun p hp => (primes p (mem_powerset.mp hd hp)).pos
    have h := countLevel_window_error s M (D.prod id) pp
    have e : countLevel (window 0 M) (D.prod id) = M/(D.prod id) := by
      rw [countLevel_window 0 M (D.prod id) pp]
      simp
    rw [e]
    have lo : ((M/(D.prod id):ℕ):ℝ) ≤ (countLevel (window s M) (D.prod id):ℝ) := by
      exact_mod_cast h.1
    have hi : (countLevel (window s M) (D.prod id):ℝ) ≤ ((M/(D.prod id):ℕ):ℝ)+1 := by
      exact_mod_cast h.2
    constructor <;> linarith
  have tr := signed_one_sided_count_transfer P.powerset (stage4Coefficient f k)
    (fun D => (countLevel (window 0 M) (D.prod id):ℝ))
    (fun D => (countLevel (window s M) (D.prod id):ℝ)) counts
  have transfer : (window 0 M).sum Hm ≤ (window s M).sum Hm+E := by
    rw [sums,sums]
    dsimp [E]
    linarith only [tr.1,tr.2]
  exact signed_band_transfer_finite A (window 0 M) (window s M) Z Y Hm Hp
    ((M:ℝ)*T) E sub (fun b _ => (bound b).1) (fun b _ => (bound b).2)
    target width transfer

end

end Erdos708
