import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Erdos708.BoundedShiftLoad
import Erdos708.Cubic
import Erdos708.Shifts

namespace Erdos708
open Finset

set_option maxHeartbeats 800000 in
/-- Uniform finite bound with a common rounded cutoff for extraction and
mixed label size. The same divisor cap is used on both sides. -/
theorem H_le_polynomial_shift_parameters (A : Finset ℕ) (s M : ℕ) (t : ℝ)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (t2 : 2 ≤ t) (scale : (A.card : ℝ)*t^16 ≤ M) (scaleCube : t^24 ≤ M)
    (divisors : ∀ h : ℕ, 0 < h → h ≤ M → (h.divisors.card : ℝ) ≤ t)
    (target : ∀ b ∈ window s M, (b.divisors.card : ℝ) ≤ t) :
    (H M A (window s M) : ℝ) ≤ 2*A.card + 352*(A.card : ℝ)/t^4 := by
  let n : ℝ := A.card
  let w := (M : ℝ)/t^8
  let W := ⌈w⌉₊
  let B := ⌊t⌋₊
  have t1 : 1 ≤ t := by linarith
  have tp : 0 < t := by linarith
  have Mp : 0 < (M : ℝ) := (show 0 < t^24 by positivity).trans_le scaleCube
  have w1 : 1 ≤ w := (le_div_iff₀ (by positivity)).mpr
    (by simpa using (pow_le_pow_right₀ t1 (show 8 ≤ 24 by decide)).trans scaleCube)
  have wLo : w ≤ (W : ℝ) := Nat.le_ceil w
  have wHi : (W : ℝ) ≤ 2*w := by
    have e := Nat.ceil_lt_add_one ((zero_le_one : (0 : ℝ) ≤ 1).trans w1)
    linarith
  have Wp : 0 < (W : ℝ) := zero_lt_one.trans_le (w1.trans wLo)
  have Bp : 0 < B := Nat.le_floor (by norm_num; linarith)
  have BHi : (B : ℝ) ≤ t := Nat.floor_le tp.le
  have cube : (M : ℝ)^2 ≤ (W : ℝ)^3 := by
    refine le_trans ?_ (pow_le_pow_left₀ (show 0 ≤ w by positivity) wLo 3)
    dsimp [w]
    rw [div_pow]
    apply (le_div_iff₀ (by positivity)).mpr
    convert mul_le_mul_of_nonneg_left scaleCube (show 0 ≤ (M : ℝ)^2 by positivity)
      using 1; ring
  have cof : (M : ℝ)*n ≤ (W : ℝ)*(W : ℝ) := by
    refine le_trans ?_ (mul_le_mul wLo wLo (show 0 ≤ w by positivity) Wp.le)
    dsimp [w]
    rw [div_mul_div_comm]
    apply (le_div_iff₀ (by positivity)).mpr
    convert mul_le_mul_of_nonneg_left scale Mp.le using 1; ring
  have space : 4*(W : ℝ)*(B : ℝ)^2 ≤ M := by
    calc
      _ ≤ 4*(2*w)*t^2 := by gcongr
      _ = (M : ℝ)*(8*t^2/t^8) := by dsimp [w]; ring
      _ ≤ _ := by
        apply mul_le_of_le_one_right Mp.le
        apply (div_le_iff₀ (by positivity)).mpr
        have big : (8 : ℝ) ≤ t^6 :=
          (by norm_num : (8 : ℝ) ≤ 2^6).trans (pow_le_pow_left₀ (by norm_num) t2 6)
        have h := mul_le_mul_of_nonneg_right big (show 0 ≤ t^2 by positivity)
        convert h using 1; ring
  have nw : n/(W : ℝ) ≤ 1/t^8 := by
    apply (div_le_div_iff₀ Wp (by positivity)).mpr
    rw [one_mul]
    refine le_trans ?_ wLo
    dsimp [w]
    apply (le_div_iff₀ (by positivity)).mpr
    convert scale using 1; ring
  have wm : (W : ℝ)/M ≤ 2/t^8 := by
    apply (div_le_iff₀ Mp).mpr
    convert wHi using 1; dsimp [w]; ring
  have finite := H_le_bounded_shift_finite A s M W W B B bounds (by exact_mod_cast Mp)
    (by exact_mod_cast Wp) (by exact_mod_cast Wp) Bp
    (by exact_mod_cast cube) (by dsimp [n] at cof; exact_mod_cast cof) (by exact_mod_cast space)
    (fun h hp hm => Nat.le_floor (divisors h hp hm)) (fun b hb => Nat.le_floor (target b hb))
  apply finite.trans
  change 2*n + (8*n*(B : ℝ)^2*W/M +
    2*(32*n*B^3*(n/W + 2*W/M) + 8*n*(n/W)*B*B))*B ≤ 2*n + 352*n/t^4
  calc
    _ = 2*n + (8*n*(B : ℝ)^2*((W : ℝ)/M) +
        2*(32*n*B^3*(n/W + 2*((W : ℝ)/M)) + 8*n*(n/W)*B*B))*B := by ring
    _ ≤ 2*n + (8*n*t^2*(2/t^8) +
        2*(32*n*t^3*(1/t^8 + 2*(2/t^8)) + 8*n*(1/t^8)*t*t))*t := by gcongr
    _ = 2*n + (32*n/t^5 + 320*n/t^4) := by field_simp [tp.ne']; ring
    _ ≤ _ := by
      have h : 32*n/t^5 ≤ 32*n/t^4 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ t1 (by decide))
      calc
        _ ≤ 2*n + (32*n/t^4 + 320*n/t^4) :=
          add_le_add_left (add_le_add_right h _) _
        _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- Density and shifts, Theorem 2. A target window ending at most at M^K
admits a uniform power saving for every fixed ε > 0 and integer K ≥ 1. -/
theorem H_polynomial_shift_asymptotic (ε : ℝ) (eps : 0 < ε) (K : ℕ) (Kp : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (A : Finset ℕ) (M s : ℕ),
      N ≤ A.card →
      (∀ a ∈ A, 0 < a ∧ a ≤ M) →
      (A.card : ℝ)^(1+ε) ≤ M →
      s+M ≤ M^K →
      (H M A (window s M) : ℝ) ≤ 2*A.card + 352*(A.card : ℝ)^(1-c) := by
  let δ : ℝ := min ε 1 / 32
  have δpos : 0 < δ := div_pos (lt_min eps zero_lt_one) (by norm_num)
  have saving : 16*δ ≤ ε := by
    have e := min_le_left ε (1 : ℝ)
    dsimp [δ]
    linarith
  have deltaBound : 24*δ ≤ 1 := by
    have e := min_le_right ε (1 : ℝ)
    dsimp [δ]
    linarith
  let e := 4*K+1
  obtain ⟨k, hk⟩ := exists_nat_ge ((e : ℝ)/δ)
  have kbig : (e : ℝ) ≤ δ*k := by
    have h := (div_le_iff₀ δpos).mp hk
    simpa [mul_comm] using h
  have kpos : 0 < k := by
    by_contra hk0
    have kz : k = 0 := by omega
    have ep : 0 < e := by dsimp [e]; positivity
    simp [kz,ep.ne'] at kbig
  let C := (k^k)^(2^k)
  obtain ⟨Q,hQ⟩ := exists_nat_ge ((2 : ℝ)^δ⁻¹)
  let N := max 8 (max C Q)
  refine ⟨4*δ,by positivity,N,?_⟩
  intro A M s hN bounds large shift
  let n : ℝ := A.card
  have n8 : 8 ≤ A.card := (le_max_left 8 (max C Q)).trans hN
  have n8r : (8 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast n8
  have n1 : 1 ≤ n := by linarith
  have np : 0 < n := by linarith
  by_cases cubic : (2*A.card-1)^3 ≤ M
  · have ne : A.Nonempty := card_pos.mp (by omega)
    have h := (H_le_two_sub_one_of_cube A M s ne bounds cubic).trans (Nat.sub_le _ _)
    have h' : (H M A (window s M) : ℝ) ≤ 2*A.card := by exact_mod_cast h
    exact h'.trans (le_add_of_nonneg_right (by positivity))
  · have upper : M ≤ A.card^4 := by
      calc
        M ≤ (2*A.card-1)^3 := (lt_of_not_ge cubic).le
        _ ≤ (2*A.card)^3 := Nat.pow_le_pow_left (Nat.sub_le _ _) 3
        _ = 8*A.card^3 := by ring
        _ ≤ _ := by
          rw [show A.card^4 = A.card*A.card^3 by ring]
          exact Nat.mul_le_mul_right _ n8
    let t := n^δ
    have t2 : 2 ≤ t := by
      have qn : Q ≤ A.card := ((le_max_right C Q).trans (le_max_right 8 _)).trans hN
      have qr : (Q : ℝ) ≤ n := by dsimp [n]; exact_mod_cast qn
      have h := Real.rpow_le_rpow (by positivity : 0 ≤ (2 : ℝ)^δ⁻¹) (hQ.trans qr) δpos.le
      rwa [Real.rpow_inv_rpow (by norm_num : (0 : ℝ) ≤ 2) δpos.ne'] at h
    have scale : n*t^16 ≤ (M : ℝ) := by
      calc
        n*t^16 = n^(1+16*δ : ℝ) := by
          dsimp [t]
          rw [← Real.rpow_natCast (n^δ) 16, ← Real.rpow_mul np.le]
          nth_rw 1 [← Real.rpow_one n]
          rw [← Real.rpow_add np]
          congr 1
          ring
        _ ≤ n^(1+ε : ℝ) := Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
        _ ≤ _ := large
    have scaleCube : t^24 ≤ (M : ℝ) := by
      dsimp [t]
      rw [← Real.rpow_natCast (n^δ) 24, ← Real.rpow_mul np.le]
      have exp : δ*(24 : ℝ) ≤ 1+ε := by linarith
      exact (Real.rpow_le_rpow_of_exponent_le n1 (by simpa using exp)).trans large
    have dBound (h : ℕ) (hp : 0 < h) (hm : h ≤ M^K) : (h.divisors.card : ℝ) ≤ t := by
      have cn : C ≤ A.card := ((le_max_left C Q).trans (le_max_right 8 _)).trans hN
      have p : h.divisors.card^k ≤ A.card^e := by
        calc
          _ ≤ C*h := divisor_count_power_bound h k hp kpos
          _ ≤ A.card * (A.card^4)^K := Nat.mul_le_mul cn (hm.trans (Nat.pow_le_pow_left upper K))
          _ = _ := by dsimp [e]; rw [← pow_mul,pow_succ]; ac_rfl
      have pr : (h.divisors.card : ℝ)^k ≤ n^e := by dsimp [n]; exact_mod_cast p
      have tp : n^e ≤ t^k := by
        dsimp [t]
        rw [← Real.rpow_natCast n e, ← Real.rpow_natCast (n^δ) k, ← Real.rpow_mul np.le]
        exact Real.rpow_le_rpow_of_exponent_le n1 kbig
      apply le_of_not_gt
      intro lt
      exact (not_lt_of_ge (pr.trans tp)) (pow_lt_pow_left₀ lt (by positivity) kpos.ne')
    have h := H_le_polynomial_shift_parameters A s M t bounds t2 scale scaleCube
      (fun h hp hm => dBound h hp (hm.trans (Nat.le_self_pow Kp.ne' M)))
      (fun b hb => by
        have i := mem_Ioc.mp hb
        exact dBound b ((Nat.zero_le s).trans_lt i.1) (i.2.trans shift))
    change _ ≤ 2*n+352*n^(1-4*δ : ℝ)
    calc
      _ ≤ 2*n+352*n/t^4 := h
      _ = _ := by
        dsimp [t]
        rw [← Real.rpow_natCast (n^δ) 4, ← Real.rpow_mul np.le, Real.rpow_sub np,
          Real.rpow_one, mul_comm 4 δ]
        ring

/-- The same bounds hold for any nonnegative shift in a residue class
with a representative satisfying the polynomial endpoint condition. -/
theorem H_polynomial_shift_periodic (ε : ℝ) (eps : 0 < ε) (K : ℝ) (Kp : 1 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (A : Finset ℕ) (M s t : ℕ),
      N ≤ A.card →
      (∀ a ∈ A, 0 < a ∧ a ≤ M) →
      (A.card : ℝ)^(1+ε) ≤ M →
      (t : ℝ)+M ≤ (M : ℝ)^K →
      Nat.ModEq (shiftPeriod M) s t →
      (H M A (window s M) : ℝ) ≤ 2*A.card + 352*(A.card : ℝ)^(1-c) := by
  let J := ⌈K⌉₊
  have KJ : K ≤ (J : ℝ) := Nat.le_ceil K
  have Jp : 0 < J := Nat.ceil_pos.mpr (zero_lt_one.trans_le Kp)
  obtain ⟨c,cp,N,h⟩ := H_polynomial_shift_asymptotic ε eps J Jp
  refine ⟨c,cp,max 1 N,?_⟩
  intro A M s t size bounds large shift eqv
  rw [H_periodic M s t A eqv]
  have n1 : (1 : ℝ) ≤ A.card := by
    exact_mod_cast (le_max_left 1 N).trans size
  have M1 : (1 : ℝ) ≤ M := (Real.one_le_rpow n1 (by linarith)).trans large
  have p := shift.trans (Real.rpow_le_rpow_of_exponent_le M1 KJ)
  rw [Real.rpow_natCast] at p
  exact h A M t ((le_max_right 1 N).trans size) bounds large (by exact_mod_cast p)

/-- Product divisibility for these residue classes follows from coverage
of all the prime-power levels. -/
theorem tau_polynomial_shift_periodic (ε : ℝ) (eps : 0 < ε) (K : ℝ) (Kp : 1 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (A : Finset ℕ) (M s t : ℕ),
      N ≤ A.card →
      (∀ a ∈ A, 0 < a ∧ a ≤ M) →
      (A.card : ℝ)^(1+ε) ≤ M →
      (t : ℝ)+M ≤ (M : ℝ)^K →
      Nat.ModEq (shiftPeriod M) s t →
      (tau A (window s M) : ℝ) ≤ 2*A.card + 352*(A.card : ℝ)^(1-c) := by
  obtain ⟨c,cp,N,h⟩ := H_polynomial_shift_periodic ε eps K Kp
  exact ⟨c,cp,N,fun A M s t size bounds large shift eqv =>
    (by exact_mod_cast tau_le_H s bounds : (tau A (window s M) : ℝ) ≤ H M A (window s M)).trans
      (h A M s t size bounds large shift eqv)⟩

end Erdos708
