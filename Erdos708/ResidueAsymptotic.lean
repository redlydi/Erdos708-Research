import Erdos708.ResidueCertificates
import Erdos708.PolynomialShift

namespace Erdos708
open Finset Polynomial

set_option maxHeartbeats 800000 in
/-- Choose the common cutoff in the certificate bound and estimate the
resulting finite error. -/
theorem H_le_residue_certificate_parameters (A : Finset ℕ) (s M : ℕ) (t : ℝ)
    (F : ℤ[X]) (nz : F ≠ 0) (D : ℕ) (deg : F.natDegree ≤ D) (dt : (D : ℝ) ≤ t)
    (slots : ExtractedSlots A M ⌈(M : ℝ)/t^8⌉₊)
    (cert : ∀ i ∈ A ×ˢ (univ : Finset Bool), additionalSlot slots i →
      2 ≤ (slotLabel slots i).primeFactors.card → (slotLabel slots i : ℤ) ∣ F.eval s)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (t2 : 2 ≤ t) (scale : (A.card : ℝ)*t^16 ≤ M) (scaleCube : t^24 ≤ M)
    (divisors : ∀ h : ℕ, 0 < h → h ≤ M → (h.divisors.card : ℝ) ≤ t)
    (target : ∀ b ∈ window s M, ((F.eval (-((b-s : ℕ) : ℤ))).natAbs.divisors.card : ℝ) ≤ t) :
    (H M A (window s M) : ℝ) ≤ 2*A.card + 1376*(A.card : ℝ)/t^4 := by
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
  have space : 8*(W : ℝ)*(B : ℝ)^2 ≤ M := by
    calc
      _ ≤ 8*(2*w)*t^2 := by gcongr
      _ = (M : ℝ)*(16*t^2/t^8) := by dsimp [w]; ring
      _ ≤ _ := by
        apply mul_le_of_le_one_right Mp.le
        apply (div_le_iff₀ (by positivity)).mpr
        have big : (16 : ℝ) ≤ t^6 :=
          (by norm_num : (16 : ℝ) ≤ 2^6).trans (pow_le_pow_left₀ (by norm_num) t2 6)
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
  have finite := H_le_residue_certificate_finite slots F nz s W B D B deg (Nat.le_floor dt) cert bounds (by exact_mod_cast Mp)
    (by exact_mod_cast Wp) (by exact_mod_cast Wp) Bp
    (by exact_mod_cast cube) (by dsimp [n] at cof; exact_mod_cast cof) (by exact_mod_cast space)
    (fun h hp hm => Nat.le_floor (divisors h hp hm)) (fun b hb => Nat.le_floor (target b hb))
  apply finite.trans
  change 2*n + (32*n*(B : ℝ)^2*W/M +
    2*(128*n*B^3*(n/W + 2*W/M) + 16*n*(n/W)*B*B))*B ≤ 2*n + 1376*n/t^4
  calc
    _ = 2*n + (32*n*(B : ℝ)^2*((W : ℝ)/M) +
        2*(128*n*B^3*(n/W + 2*((W : ℝ)/M)) + 16*n*(n/W)*B*B))*B := by ring
    _ ≤ 2*n + (32*n*t^2*(2/t^8) +
        2*(128*n*t^3*(1/t^8 + 2*(2/t^8)) + 16*n*(1/t^8)*t*t))*t := by gcongr
    _ = 2*n + (96*n/t^5 + 1280*n/t^4) := by field_simp [tp.ne']; ring
    _ ≤ _ := by
      have h : 96*n/t^5 ≤ 96*n/t^4 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ t1 (by decide))
      calc
        _ ≤ 2*n + (96*n/t^4 + 1280*n/t^4) :=
          add_le_add_left (add_le_add_right h _) _
        _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- The uniform estimate only requires divisibility by the additional
mixed labels of an extraction at the proof cutoff. -/
theorem H_residue_certificate_additional (ε : ℝ) (eps : 0 < ε) (D K : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (A : Finset ℕ) (M s : ℕ) (F : ℤ[X]),
      N ≤ A.card →
      (∀ a ∈ A, 0 < a ∧ a ≤ M) →
      (A.card : ℝ)^(1+ε) ≤ M →
      F ≠ 0 → F.natDegree ≤ D → (∀ j, (F.coeff j).natAbs ≤ M^K) →
      (∃ slots : ExtractedSlots A M ⌈(M : ℝ)/((A.card : ℝ)^(min ε 1 / 32 : ℝ))^8⌉₊,
        ∀ i ∈ A ×ˢ (univ : Finset Bool), additionalSlot slots i →
          2 ≤ (slotLabel slots i).primeFactors.card → (slotLabel slots i : ℤ) ∣ F.eval s) →
      (H M A (window s M) : ℝ) ≤ 2*A.card + 1376*(A.card : ℝ)^(1-c) := by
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
  let J := max 1 (D+K)
  let e := 4*J+2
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
  let R : ℝ := max 2 (D : ℝ)
  obtain ⟨Q,hQ⟩ := exists_nat_ge (R^δ⁻¹)
  let N := max (max 8 (D+1)) (max C Q)
  refine ⟨4*δ,by positivity,N,?_⟩
  intro A M s F hN bounds large nz deg coeff ⟨slots,cert⟩
  let n : ℝ := A.card
  have n8 : 8 ≤ A.card := (le_max_left 8 (D+1)).trans ((le_max_left _ (max C Q)).trans hN)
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
    have tr : R ≤ t := by
      have qn : Q ≤ A.card := ((le_max_right C Q).trans (le_max_right (max 8 (D+1)) _)).trans hN
      have qr : (Q : ℝ) ≤ n := by dsimp [n]; exact_mod_cast qn
      have h := Real.rpow_le_rpow (by positivity : 0 ≤ R^δ⁻¹) (hQ.trans qr) δpos.le
      rwa [Real.rpow_inv_rpow (by dsimp [R]; positivity) δpos.ne'] at h
    have t2 : 2 ≤ t := (le_max_left 2 (D : ℝ)).trans tr
    have dt : (D : ℝ) ≤ t := (le_max_right 2 (D : ℝ)).trans tr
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
    have dBound (h : ℕ) (hp : 0 < h) (hm : h ≤ (D+1) * M^J) : (h.divisors.card : ℝ) ≤ t := by
      have cn : C ≤ A.card := ((le_max_left C Q).trans (le_max_right (max 8 (D+1)) _)).trans hN
      have p : h.divisors.card^k ≤ A.card^e := by
        calc
          _ ≤ C*h := divisor_count_power_bound h k hp kpos
          _ ≤ A.card * (A.card * (A.card^4)^J) := by
            have DN : D+1 ≤ A.card :=
              (le_max_right 8 (D+1)).trans ((le_max_left _ (max C Q)).trans hN)
            exact Nat.mul_le_mul cn (hm.trans (Nat.mul_le_mul DN (Nat.pow_le_pow_left upper J)))
          _ = _ := by dsimp [e]; rw [← pow_mul, pow_add]; ring
      have pr : (h.divisors.card : ℝ)^k ≤ n^e := by dsimp [n]; exact_mod_cast p
      have tp : n^e ≤ t^k := by
        dsimp [t]
        rw [← Real.rpow_natCast n e, ← Real.rpow_natCast (n^δ) k, ← Real.rpow_mul np.le]
        exact Real.rpow_le_rpow_of_exponent_le n1 kbig
      apply le_of_not_gt
      intro lt
      exact (not_lt_of_ge (pr.trans tp)) (pow_lt_pow_left₀ lt (by positivity) kpos.ne')
    have Mp : 0 < M := by
      have p : 0 < (M : ℝ) := (show 0 < t^24 by positivity).trans_le scaleCube
      exact_mod_cast p
    have h := H_le_residue_certificate_parameters A s M t F nz D deg dt slots cert bounds t2
      scale scaleCube
      (fun h hp hm => dBound h hp (hm.trans (le_trans (Nat.le_self_pow (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (D+K)))) M)
        (by simpa only [one_mul] using Nat.mul_le_mul_right (M^J) (show 1 ≤ D+1 by omega)))))
      (fun b hb => by
        have i := mem_Ioc.mp hb
        let h := (F.eval (-((b-s : ℕ) : ℤ))).natAbs
        change (h.divisors.card : ℝ) ≤ t
        by_cases zero : h = 0
        · simp [zero]; positivity
        apply dBound h (Nat.pos_of_ne_zero zero)
        have ip : b-s ≤ M := by omega
        exact (polynomial_eval_neg_natAbs_le F M D K (b-s) Mp ip deg coeff).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Mp (le_max_right 1 (D+K)))))
    change _ ≤ 2*n+1376*n^(1-4*δ : ℝ)
    calc
      _ ≤ 2*n+1376*n/t^4 := h
      _ = _ := by
        dsimp [t]
        rw [← Real.rpow_natCast (n^δ) 4, ← Real.rpow_mul np.le, Real.rpow_sub np,
          Real.rpow_one, mul_comm 4 δ]
        ring

/-- A polynomial certificate modulo lcm(1,…,M) gives a power saving
uniformly in the source, shift, and certificate. -/
theorem H_residue_certificate_asymptotic (ε : ℝ) (eps : 0 < ε) (D : ℕ) (K : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (A : Finset ℕ) (M s : ℕ) (F : ℤ[X]),
      N ≤ A.card →
      (∀ a ∈ A, 0 < a ∧ a ≤ M) →
      (A.card : ℝ)^(1+ε) ≤ M →
      F ≠ 0 → F.natDegree ≤ D → (∀ j, ((F.coeff j).natAbs : ℝ) ≤ (M : ℝ)^K) →
      (shiftPeriod M : ℤ) ∣ F.eval s →
      (H M A (window s M) : ℝ) ≤ 2*A.card + 1376*(A.card : ℝ)^(1-c) := by
  let J := ⌈K⌉₊
  obtain ⟨c,cp,N,h⟩ := H_residue_certificate_additional ε eps D J
  refine ⟨c,cp,max 1 N,?_⟩
  intro A M s F size bounds large nz deg coeff cert
  have n1 : (1 : ℝ) ≤ A.card := by exact_mod_cast (le_max_left 1 N).trans size
  have M1 : (1 : ℝ) ≤ M := (Real.one_le_rpow n1 (by linarith)).trans large
  refine h A M s F ((le_max_right 1 N).trans size) bounds large nz deg ?_ ?_
  · intro j
    have hc := (coeff j).trans (Real.rpow_le_rpow_of_exponent_le M1 (Nat.le_ceil K))
    rw [Real.rpow_natCast] at hc
    exact_mod_cast hc
  · let W := ⌈(M : ℝ)/((A.card : ℝ)^(min ε 1 / 32 : ℝ))^8⌉₊
    have wp : 0 < W := Nat.ceil_pos.mpr (div_pos (zero_lt_one.trans_le M1) (by positivity))
    obtain ⟨slots⟩ := extracted_slots_exists A M W wp bounds
    refine ⟨slots,?_⟩
    intro i hi _ _
    have row := (mem_product.mp hi).1
    have ap := (bounds i.1 row).1
    have d := (slotLabel_unitary slots i row ap).1
    have low := Nat.pos_of_dvd_of_pos d ap
    have high := (Nat.le_of_dvd ap d).trans (bounds i.1 row).2
    have dvdPeriod : slotLabel slots i ∣ shiftPeriod M :=
      dvd_lcm (f := id) (mem_Icc.mpr ⟨low,high⟩ : slotLabel slots i ∈ Icc 1 M)
    exact (show (slotLabel slots i : ℤ) ∣ shiftPeriod M by exact_mod_cast dvdPeriod).trans cert

/-- The certified bound for prime-power coverage implies the same
bound for the product-divisibility objective. -/
theorem tau_residue_certificate_asymptotic (ε : ℝ) (eps : 0 < ε) (D : ℕ) (K : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (A : Finset ℕ) (M s : ℕ) (F : ℤ[X]),
      N ≤ A.card →
      (∀ a ∈ A, 0 < a ∧ a ≤ M) →
      (A.card : ℝ)^(1+ε) ≤ M →
      F ≠ 0 → F.natDegree ≤ D → (∀ j, ((F.coeff j).natAbs : ℝ) ≤ (M : ℝ)^K) →
      (shiftPeriod M : ℤ) ∣ F.eval s →
      (tau A (window s M) : ℝ) ≤ 2*A.card + 1376*(A.card : ℝ)^(1-c) := by
  obtain ⟨c,cp,N,h⟩ := H_residue_certificate_asymptotic ε eps D K
  exact ⟨c,cp,N,fun A M s F size bounds large nz deg coeff cert =>
    (by exact_mod_cast tau_le_H s bounds : (tau A (window s M) : ℝ) ≤ H M A (window s M)).trans
      (h A M s F size bounds large nz deg coeff cert)⟩

end Erdos708
