import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Erdos708.LargeM
import Erdos708.Cubic

namespace Erdos708
open Finset

private theorem ceil_le_twice {x : ℝ} (one : 1 ≤ x) : (↑⌈x⌉₊ : ℝ) ≤ 2*x := by
  have h := Nat.ceil_lt_add_one ((zero_le_one : (0 : ℝ) ≤ 1).trans one)
  linarith

set_option maxHeartbeats 1000000 in
/-- Power-free parameter calculation. The later substitution is
t = n^(ε'/32), with ε' = min(ε,1), and y² = n. -/
theorem H_le_largeM_parameters (A : Finset ℕ) (s M : ℕ) (y t : ℝ)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (yone : 1 ≤ y) (tone : 2 ≤ t) (ysq : y^2 = (A.card : ℝ))
    (large : y^3*t^24 ≤ (M : ℝ))
    (divisors : ∀ h : ℕ, 0 < h → h ≤ M → (h.divisors.card : ℝ) ≤ t) :
    (H M A (window s M) : ℝ) ≤ 2*A.card + 304*(A.card : ℝ)/t^4 := by
  let n : ℝ := A.card
  have yp : 0 < y := by linarith
  have tp : 0 < t := by linarith
  have t1 : 1 ≤ t := by linarith
  have Mpos : 0 < (M : ℝ) := (show 0 < y^3*t^24 by positivity).trans_le large
  let w := (M : ℝ)/t^8
  let ell := (M : ℝ)/(y*t^8)
  let W := ⌈w⌉₊
  let L := ⌈ell⌉₊
  let B := ⌊t⌋₊
  have scale : y*t^8 ≤ (M : ℝ) := by
    refine le_trans ?_ large
    exact mul_le_mul (by simpa using pow_le_pow_right₀ yone (show 1 ≤ 3 by decide))
      (pow_le_pow_right₀ t1 (by decide)) (by positivity) (by positivity)
  have ellOne : 1 ≤ ell := (le_div_iff₀ (by positivity)).mpr (by simpa using scale)
  have wOne : 1 ≤ w := by
    apply (le_div_iff₀ (by positivity)).mpr
    simpa using ((le_mul_of_one_le_left (show 0 ≤ t^8 by positivity) yone).trans scale)
  have wLo : w ≤ (W : ℝ) := Nat.le_ceil w
  have wHi : (W : ℝ) ≤ 2*w := ceil_le_twice wOne
  have lLo : ell ≤ (L : ℝ) := Nat.le_ceil ell
  have lHi : (L : ℝ) ≤ 2*ell := ceil_le_twice ellOne
  have wp : 0 < (W : ℝ) := zero_lt_one.trans_le (wOne.trans wLo)
  have lp : 0 < (L : ℝ) := zero_lt_one.trans_le (ellOne.trans lLo)
  have b1 : 1 ≤ B := Nat.le_floor (by norm_num; linarith)
  have bHi : (B : ℝ) ≤ t := Nat.floor_le (by positivity)
  have cube : (M : ℝ)^2 ≤ (L : ℝ)^3 := by
    refine le_trans ?_ (pow_le_pow_left₀ (show 0 ≤ ell by dsimp [ell]; positivity) lLo 3)
    dsimp [ell]
    rw [div_pow]
    apply (le_div_iff₀ (by positivity)).mpr
    have mul := mul_le_mul_of_nonneg_left large (show 0 ≤ (M : ℝ)^2 by positivity)
    convert mul using 1; ring
  have cof : (M : ℝ)*n ≤ (L : ℝ)*(W : ℝ) := by
    refine le_trans ?_ (mul_le_mul lLo wLo (by dsimp [w]; positivity) lp.le)
    dsimp [ell,w]
    rw [div_mul_div_comm]
    apply (le_div_iff₀ (by positivity)).mpr
    have ellScale : y^3*t^16 ≤ (M : ℝ) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t1 (show 16 ≤ 24 by decide)) (by positivity)).trans large
    have mul := mul_le_mul_of_nonneg_left ellScale Mpos.le
    change y^2 = n at ysq
    rw [← ysq]
    convert mul using 1; ring
  have space : 4*(L : ℝ)*(B : ℝ)^2 ≤ M := by
    have bSq := pow_le_pow_left₀ (show 0 ≤ (B : ℝ) by positivity) bHi 2
    calc
      _ ≤ 4*(2*ell)*t^2 := mul_le_mul (mul_le_mul_of_nonneg_left lHi (by norm_num))
        bSq (by positivity) (by dsimp [ell]; positivity)
      _ ≤ _ := by
        dsimp [ell]
        rw [show 4*(2*((M : ℝ)/(y*t^8)))*t^2 = (M : ℝ)*(8*t^2/(y*t^8)) by ring]
        apply mul_le_of_le_one_right Mpos.le
        apply (div_le_iff₀ (by positivity)).mpr
        have big : (8 : ℝ) ≤ t^6 :=
          (by norm_num : (8 : ℝ) ≤ 2^6).trans (pow_le_pow_left₀ (by norm_num) tone 6)
        have h : 8*t^2 ≤ t^8 := by
          calc
            _ ≤ t^6*t^2 := mul_le_mul_of_nonneg_right big (by positivity)
            _ = _ := by ring
        simpa using h.trans (le_mul_of_one_le_left (by positivity : 0 ≤ t^8) yone)
  have finite := H_le_largeM_finite A s M W L B bounds (by exact_mod_cast Mpos)
    (by exact_mod_cast wp) (by exact_mod_cast lp) (by omega)
    (by exact_mod_cast cube) (by dsimp [n] at cof; exact_mod_cast cof) (by exact_mod_cast space)
    (fun h hp hm => Nat.le_floor (divisors h hp hm))
  have nw : n/(W : ℝ) ≤ 1/t^8 := by
    apply (div_le_div_iff₀ wp (by positivity)).mpr
    rw [one_mul]
    refine le_trans ?_ wLo
    dsimp [w]
    apply (le_div_iff₀ (by positivity)).mpr
    have e : y^3*t^16 ≤ (M : ℝ) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t1 (show 16 ≤ 24 by decide)) (by positivity)).trans large
    have y3 : y^2 ≤ y^3 := pow_le_pow_right₀ yone (by decide)
    change y^2 = n at ysq
    rw [← ysq]
    calc
      _ = y^2*t^16 := by ring
      _ ≤ y^3*t^16 := mul_le_mul_of_nonneg_right y3 (by positivity)
      _ ≤ _ := e
  have wm : (W : ℝ)/M ≤ 2/t^8 := by
    apply (div_le_iff₀ Mpos).mpr
    convert wHi using 1; ring
  have lm : (L : ℝ)/M ≤ 2/(y*t^8) := by
    apply (div_le_iff₀ Mpos).mpr
    convert lHi using 1; ring
  have lms : (L : ℝ)/M ≤ 2/t^8 := lm.trans
    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (le_mul_of_one_le_left (by positivity) yone))
  have overflow : 8*n*(B : ℝ)^2*L/M ≤ 16*n/t^6 := by
    calc
      _ = 8*n*(B : ℝ)^2*((L : ℝ)/M) := by ring
      _ ≤ 8*n*t^2*(2/t^8) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) bHi 2)
          (by positivity)) lms (by positivity) (by positivity)
      _ = _ := by field_simp [tp.ne']; ring
  have square : (2*n)^2*(L : ℝ)^2/(M : ℝ)^2 ≤ 16*n/t^16 := by
    calc
      _ = (2*n)^2*((L : ℝ)/M)^2 := by rw [div_pow]; ring
      _ ≤ (2*n)^2*(2/(y*t^8))^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) lm 2) (by positivity)
      _ = _ := by
        change y^2 = n at ysq
        rw [← ysq]
        field_simp [yp.ne',tp.ne']
        ring
  have inner : 4*n*(B : ℝ)*(n/W+2*W/M) ≤ 20*n/t^7 := by
    calc
      _ = 4*n*(B : ℝ)*(n/W+2*((W : ℝ)/M)) := by ring
      _ ≤ 4*n*t*(1/t^8+2*(2/t^8)) := mul_le_mul
        (mul_le_mul_of_nonneg_left bHi (by positivity))
        (add_le_add nw (mul_le_mul_of_nonneg_left wm (by norm_num)))
        (by positivity) (by positivity)
      _ = _ := by field_simp [tp.ne']; ring
  have collisions : 4*(B : ℝ)^2*(4*n*B*(n/W+2*W/M) +
      (2*n)^2*(L : ℝ)^2/(M : ℝ)^2) ≤ 80*n/t^5+64*n/t^14 := by
    calc
      _ ≤ 4*t^2*(20*n/t^7+16*n/t^16) := mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) bHi 2) (by norm_num))
        (add_le_add inner square) (by positivity) (by positivity)
      _ = _ := by field_simp [tp.ne']; ring
  apply finite.trans
  calc
    _ ≤ 2*n + (16*n/t^6+2*(80*n/t^5+64*n/t^14))*t := by
      exact add_le_add_left (mul_le_mul
        (add_le_add overflow (mul_le_mul_of_nonneg_left collisions (by norm_num)))
        bHi (by positivity) (by positivity)) _
    _ = 2*n + (16*n/t^5+160*n/t^4+128*n/t^13) := by field_simp [tp.ne']; ring
    _ ≤ _ := by
      change _ ≤ 2*n+304*n/t^4
      have a : 16*n/t^5 ≤ 16*n/t^4 := div_le_div_of_nonneg_left (by positivity)
        (by positivity) (pow_le_pow_right₀ t1 (by decide))
      have b : 128*n/t^13 ≤ 128*n/t^4 := div_le_div_of_nonneg_left (by positivity)
        (by positivity) (pow_le_pow_right₀ t1 (by decide))
      calc
        _ ≤ 2*n + (16*n/t^4+160*n/t^4+128*n/t^4) :=
          add_le_add_left (add_le_add (add_le_add a le_rfl) b) _
        _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- Uniform large-M estimate of the prime-power covering report.
The positive saving c and the size threshold N depend only on ε.
The numerical error constant is 304 for the rounded parameters above. -/
theorem H_largeM_asymptotic (ε : ℝ) (eps : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (A : Finset ℕ) (M s : ℕ),
      N ≤ A.card →
      (∀ a ∈ A, 0 < a ∧ a ≤ M) →
      (A.card : ℝ)^(3/2+ε) ≤ M →
      (H M A (window s M) : ℝ) ≤ 2*A.card + 304*(A.card : ℝ)^(1-c) := by
  let δ : ℝ := min ε 1 / 32
  have δpos : 0 < δ := div_pos (lt_min eps zero_lt_one) (by norm_num)
  have saving : 24*δ ≤ ε := by
    have := min_le_left ε (1 : ℝ)
    dsimp [δ]
    linarith
  obtain ⟨k, hk⟩ := exists_nat_ge ((5 : ℝ)/δ)
  have kbig : 5 ≤ δ*k := by
    have h := (div_le_iff₀ δpos).mp hk
    simpa [mul_comm] using h
  have kpos : 0 < k := by
    by_contra hk0
    have kz : k = 0 := by omega
    norm_num [kz] at kbig
  let C := (k^k)^(2^k)
  obtain ⟨Q,hQ⟩ := exists_nat_ge ((2 : ℝ)^δ⁻¹)
  let N := max 8 (max C Q)
  refine ⟨4*δ,by positivity,N,?_⟩
  intro A M s hN bounds large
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
    let y := n^(1/2 : ℝ)
    let t := n^δ
    have ys : y^2 = n := by
      dsimp [y]
      rw [← Real.rpow_natCast, ← Real.rpow_mul np.le]
      norm_num
    have y1 : 1 ≤ y := Real.one_le_rpow n1 (by norm_num)
    have t2 : 2 ≤ t := by
      have qn : Q ≤ A.card := ((le_max_right C Q).trans (le_max_right 8 _)).trans hN
      have qr : (Q : ℝ) ≤ n := by dsimp [n]; exact_mod_cast qn
      have h := Real.rpow_le_rpow (by positivity : 0 ≤ (2 : ℝ)^δ⁻¹) (hQ.trans qr) δpos.le
      rwa [Real.rpow_inv_rpow (by norm_num : (0 : ℝ) ≤ 2) δpos.ne'] at h
    have scale : y^3*t^24 ≤ (M : ℝ) := by
      calc
        y^3*t^24 = n^(3/2+24*δ : ℝ) := by
          dsimp [y,t]
          rw [← Real.rpow_natCast (n^(1/2 : ℝ)) 3, ← Real.rpow_natCast (n^δ) 24,
            ← Real.rpow_mul np.le, ← Real.rpow_mul np.le, ← Real.rpow_add np]
          congr 1
          ring
        _ ≤ n^(3/2+ε : ℝ) := Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
        _ ≤ _ := large
    have dBound (h : ℕ) (hp : 0 < h) (hm : h ≤ M) : (h.divisors.card : ℝ) ≤ t := by
      have cn : C ≤ A.card := ((le_max_left C Q).trans (le_max_right 8 _)).trans hN
      have p : h.divisors.card^k ≤ A.card^5 := by
        calc
          _ ≤ C*h := divisor_count_power_bound h k hp kpos
          _ ≤ A.card * A.card^4 := Nat.mul_le_mul cn (hm.trans upper)
          _ = _ := by ring
      have pr : (h.divisors.card : ℝ)^k ≤ n^5 := by dsimp [n]; exact_mod_cast p
      have tp : n^5 ≤ t^k := by
        dsimp [t]
        rw [← Real.rpow_natCast n 5, ← Real.rpow_natCast (n^δ) k, ← Real.rpow_mul np.le]
        exact Real.rpow_le_rpow_of_exponent_le n1 kbig
      apply le_of_not_gt
      intro lt
      exact (not_lt_of_ge (pr.trans tp)) (pow_lt_pow_left₀ lt (by positivity) kpos.ne')
    have h := H_le_largeM_parameters A s M y t bounds y1 t2 ys scale dBound
    change _ ≤ 2*n+304*n^(1-4*δ : ℝ)
    calc
      _ ≤ 2*n+304*n/t^4 := h
      _ = _ := by
        dsimp [t]
        rw [← Real.rpow_natCast (n^δ) 4, ← Real.rpow_mul np.le, Real.rpow_sub np,
          Real.rpow_one, mul_comm 4 δ]
        ring

/-- The same uniform saving applies to the original product-cover
objective via τ ≤ H. -/
theorem tau_largeM_asymptotic (ε : ℝ) (eps : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (A : Finset ℕ) (M s : ℕ),
      N ≤ A.card →
      (∀ a ∈ A, 0 < a ∧ a ≤ M) →
      (A.card : ℝ)^(3/2+ε) ≤ M →
      (tau A (window s M) : ℝ) ≤ 2*A.card + 304*(A.card : ℝ)^(1-c) := by
  obtain ⟨c,cp,N,h⟩ := H_largeM_asymptotic ε eps
  exact ⟨c,cp,N,fun A M s size bounds large =>
    (by exact_mod_cast tau_le_H s bounds : (tau A (window s M) : ℝ) ≤ H M A (window s M)).trans
      (h A M s size bounds large)⟩

end Erdos708
