import Erdos708.ArithmeticMoments
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace Erdos708
open Finset

def maskDelta (f : Finset ℕ → ℝ) (D : Finset ℕ) : ℝ :=
  ∑ E ∈ D.powerset, (-1 : ℝ)^(D.card - E.card)*f E

private theorem delta_insert (f : Finset ℕ → ℝ) (p : ℕ) (D : Finset ℕ) (hp : p ∉ D) :
    maskDelta f (insert p D) = maskDelta (fun E => f (insert p E)) D - maskDelta f D := by
  unfold maskDelta
  rw [sum_powerset_insert hp,sub_eq_add_neg,add_comm,← sum_neg_distrib]
  congr 1
  · apply sum_congr rfl
    intro E he
    have h : p ∉ E := fun e => hp (mem_powerset.mp he e)
    rw [card_insert_of_not_mem hp,card_insert_of_not_mem h,Nat.add_sub_add_right]
  · apply sum_congr rfl
    intro E he
    have le := card_le_card (mem_powerset.mp he)
    rw [card_insert_of_not_mem hp,show D.card+1-E.card = D.card-E.card+1 by omega,pow_succ]
    ring

theorem mask_interpolation (f : Finset ℕ → ℝ) (B : Finset ℕ) :
    ∑ D ∈ B.powerset, maskDelta f D = f B := by
  induction B using Finset.induction_on generalizing f with
  | empty => simp [maskDelta]
  | @insert p B hp ih =>
    rw [sum_powerset_insert hp]
    have e : (∑ D ∈ B.powerset, maskDelta f (insert p D)) =
        ∑ D ∈ B.powerset, (maskDelta (fun E => f (insert p E)) D - maskDelta f D) :=
      sum_congr rfl fun D hd => delta_insert f p D (fun h => hp (mem_powerset.mp hd h))
    rw [e,sum_sub_distrib,ih,ih]
    ring

theorem interpolated_moment_transfer (P : Finset ℕ) (Z N : ℕ) (z : 1 < Z) (np : 0 < N)
    (C : ℝ) (c : 0 ≤ C) (primes : ∀ p ∈ P, p.Prime) (lower : ∀ p ∈ P, Z ≤ p)
    (f : Finset ℕ → ℝ) (coeff : ∀ D ⊆ P, D.Nonempty → D.prod id ≤ N →
      |maskDelta f D| ≤ C^D.card) :
    let S := P.powerset.filter (fun D => D.prod id ≤ N)
    |(∑ D ∈ S, maskDelta f D / ((D.prod id : ℕ) : ℝ)) -
      (∑ b ∈ window 0 N, f (P.filter (· ∣ b)))/(N : ℝ)| ≤
      C*(Real.log 4/Real.log Z)*Real.exp (C*∑ p ∈ P, (1 : ℝ)/p) := by
  classical
  dsimp only
  let S := P.powerset.filter (fun D => D.prod id ≤ N)
  have eq (b : ℕ) (hb : b ∈ window 0 N) :
      (∑ D ∈ S, if D.prod id ∣ b then maskDelta f D else 0) = f (P.filter (· ∣ b)) := by
    have bh : 0 < b ∧ b ≤ N := by simpa [window] using hb
    have masks : S.filter (fun D => D.prod id ∣ b) = (P.filter (· ∣ b)).powerset := by
      ext D
      simp only [S,mem_filter,mem_powerset]
      constructor
      · rintro ⟨⟨sub,_⟩,dv⟩ p hp
        exact mem_filter.mpr ⟨sub hp,dvd_trans (dvd_prod_of_mem id hp) dv⟩
      · intro sub
        have h : D ⊆ P := sub.trans (filter_subset _ _)
        have dv : D.prod id ∣ b := prod_primes_dvd b (s := D)
          (fun p hp => (primes p (h hp)).prime) (fun _ hp => (mem_filter.mp (sub hp)).2)
        exact ⟨⟨h,(Nat.le_of_dvd bh.1 dv).trans bh.2⟩,dv⟩
    rw [← sum_filter,masks,mask_interpolation]
  have h := arithmetic_moment_transfer P Z N z np C c primes lower (maskDelta f) coeff
  dsimp only at h
  rw [sum_congr rfl eq] at h
  exact h


/-- The lower hinge has increments at most one. Pair submasks across one
coordinate to bound its nonconstant coefficients. -/
theorem lower_hinge_moment_transfer (P : Finset ℕ) (Z N : ℕ) (z : 1 < Z) (np : 0 < N)
    (primes : ∀ p ∈ P, p.Prime) (lower : ∀ p ∈ P, Z ≤ p)
    (w : ℕ → ℝ) (prices : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) (d : ℝ) :
    let S := P.powerset.filter (fun D => D.prod id ≤ N)
    let L := fun B : Finset ℕ => max (B.sum w - d - 1) 0
    |(∑ D ∈ S, maskDelta L D / ((D.prod id : ℕ) : ℝ)) -
      (∑ b ∈ window 0 N, L (P.filter (· ∣ b)))/(N : ℝ)| ≤
      2*(Real.log 4/Real.log Z)*Real.exp (2*∑ p ∈ P, (1 : ℝ)/p) := by
  classical
  let L := fun B : Finset ℕ => max (B.sum w - d - 1) 0
  apply interpolated_moment_transfer P Z N z np 2 (by norm_num) primes lower L
  intro D sub ne _
  obtain ⟨p,hp⟩ := ne
  obtain ⟨lo,hi⟩ := prices p (sub hp)
  let T := D.erase p
  have pt : p ∉ T := not_mem_erase _ _
  have de : D = insert p T := (insert_erase hp).symm
  rw [de,delta_insert L p T pt,card_insert_of_not_mem pt]
  unfold maskDelta
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have step (E : Finset ℕ) (he : E ∈ T.powerset) :
      |(-1 : ℝ)^(T.card-E.card)*L (insert p E) - (-1 : ℝ)^(T.card-E.card)*L E| ≤ 1 := by
    have pe : p ∉ E := fun h => pt (mem_powerset.mp he h)
    rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_le]
    dsimp [L]
    rw [sum_insert pe]
    constructor <;> simp only [max_def] <;> split_ifs <;> linarith
  refine (sum_le_sum step).trans ?_
  simp only [sum_const,nsmul_eq_mul,mul_one,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)

/-- Uniform little-o statement with the prime threshold chosen before the
residual budget, the prime set, the prices and the hinge threshold. -/
theorem lower_hinge_transfer_uniform (K ε : ℝ) (he : 0 < ε) :
    ∃ Z : ℕ, ∀ (P : Finset ℕ) (N : ℕ), 0 < N →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Z ≤ p) →
      (∑ p ∈ P, (1 : ℝ)/p) ≤ K →
      ∀ w : ℕ → ℝ, (∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) → ∀ d : ℝ,
        let S := P.powerset.filter (fun D => D.prod id ≤ N)
        let L := fun B : Finset ℕ => max (B.sum w - d - 1) 0
        |(∑ D ∈ S, maskDelta L D / ((D.prod id : ℕ) : ℝ)) -
          (∑ b ∈ window 0 N, L (P.filter (· ∣ b)))/(N : ℝ)| < ε := by
  let A := 2*Real.log 4*Real.exp (2*K)
  obtain ⟨Z,hz⟩ := exists_nat_gt (max 1 (Real.exp (A/ε)))
  have h : (1 : ℝ) < Z := (le_max_left _ _).trans_lt hz
  have z : 1 < Z := by exact_mod_cast h
  have logz : A/ε < Real.log Z := (Real.lt_log_iff_exp_lt (by linarith : (0:ℝ) < Z)).mpr
    ((le_max_right _ _).trans_lt hz)
  refine ⟨Z,?_⟩
  intro P N np primes lower mass w prices d
  refine lt_of_le_of_lt (lower_hinge_moment_transfer P Z N z np primes lower w prices d) ?_
  have lp := Real.log_pos h
  have l4 := Real.log_pos (by norm_num : (1:ℝ) < 4)
  calc
    _ ≤ 2*(Real.log 4/Real.log Z)*Real.exp (2*K) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by gcongr)) (by positivity)
    _ = A/Real.log Z := by dsimp [A]; ring
    _ < ε := (div_lt_iff₀ lp).mpr (by rw [mul_comm]; exact (div_lt_iff₀ he).mp logz)

end Erdos708
