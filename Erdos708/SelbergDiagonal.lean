import Erdos708.AnchorSieve
import Mathlib.Data.Nat.Totient

namespace Erdos708
open Finset
noncomputable section

theorem selberg_pair_diagonal (d e R : ℕ) (dp : 0 < d) (ep : 0 < e)
    (dr : d ≤ R) :
    (1:ℝ)/(d.lcm e:ℕ) =
      (∑ k ∈ Icc 1 R, if k ∣ d ∧ k ∣ e then (k.totient:ℝ) else 0)/
        ((d:ℝ)*(e:ℝ)) := by
  classical
  have gp : 0 < d.gcd e := Nat.gcd_pos_of_pos_left e dp
  have same : (Icc 1 R).filter (fun k => k ∣ d ∧ k ∣ e) = (d.gcd e).divisors := by
    ext k
    simp only [mem_filter,mem_Icc,Nat.mem_divisors]
    constructor
    · rintro ⟨_,kd,ke⟩
      exact ⟨Nat.dvd_gcd kd ke,gp.ne'⟩
    · rintro ⟨kg,_⟩
      have kd := kg.trans (Nat.gcd_dvd_left d e)
      exact ⟨⟨Nat.pos_of_dvd_of_pos kg gp,(Nat.le_of_dvd dp kd).trans dr⟩,
        kd,kg.trans (Nat.gcd_dvd_right d e)⟩
  rw [← sum_filter,same]
  have s : (∑ k ∈ (d.gcd e).divisors, (k.totient:ℝ)) = (d.gcd e:ℕ) := by
    exact_mod_cast Nat.sum_totient (d.gcd e)
  rw [s]
  have dl : (0:ℝ) < d := by exact_mod_cast dp
  have el : (0:ℝ) < e := by exact_mod_cast ep
  have lp : (0:ℝ) < (d.lcm e:ℕ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.lcm_ne_zero dp.ne' ep.ne')
  have g : ((d.gcd e:ℕ):ℝ)*(d.lcm e:ℕ) = (d:ℝ)*(e:ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm d e
  field_simp [dl.ne',el.ne',lp.ne']
  nlinarith only [g]

theorem selberg_quadratic_diagonal (R : ℕ) (w : ℕ → ℝ) :
    (∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R, w d*w e/((d.lcm e:ℕ):ℝ)) =
      ∑ k ∈ Icc 1 R, (k.totient:ℝ)*
        (∑ d ∈ Icc 1 R, if k ∣ d then w d/(d:ℝ) else 0)^2 := by
  classical
  let D := Icc 1 R
  let f := fun k d : ℕ => if k ∣ d then w d/(d:ℝ) else 0
  have p (d : ℕ) (hd : d ∈ D) (e : ℕ) (he : e ∈ D) :
      w d*w e/((d.lcm e:ℕ):ℝ) =
        ∑ k ∈ D, (k.totient:ℝ)*(f k d*f k e) := by
    have dp : 0 < d := (mem_Icc.mp hd).1
    have ep : 0 < e := (mem_Icc.mp he).1
    have h := selberg_pair_diagonal d e R dp ep (mem_Icc.mp hd).2
    calc
      _ = w d*w e*(1/((d.lcm e:ℕ):ℝ)) := by ring
      _ = _ := by
        rw [h]
        calc
          _ = ∑ k ∈ D, (w d*w e)*(if k ∣ d ∧ k ∣ e then (k.totient:ℝ) else 0)/
              ((d:ℝ)*(e:ℝ)) := by
            simp only [div_eq_mul_inv, D, mul_sum, sum_mul]
            apply sum_congr rfl
            intro k _
            ring
          _ = _ := by
            apply sum_congr rfl
            intro k _
            by_cases kd : k ∣ d <;> by_cases ke : k ∣ e <;>
              simp [f,kd,ke,div_eq_mul_inv] <;> ring
        /- The finite sum above is expanded before normalization. -/
        
  change (∑ d ∈ D, ∑ e ∈ D, _) = ∑ k ∈ D, (k.totient:ℝ)*(∑ d ∈ D, f k d)^2
  calc
    _ = ∑ d ∈ D, ∑ e ∈ D, ∑ k ∈ D, (k.totient:ℝ)*(f k d*f k e) := by
      exact sum_congr rfl fun d hd => sum_congr rfl fun e he => p d hd e he
    _ = _ := by
      calc
        _ = ∑ d ∈ D, ∑ k ∈ D, ∑ e ∈ D, (k.totient:ℝ)*(f k d*f k e) := by
          apply sum_congr rfl
          intro d _
          exact sum_comm
        _ = ∑ k ∈ D, ∑ d ∈ D, ∑ e ∈ D, (k.totient:ℝ)*(f k d*f k e) := sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro k _
          rw [pow_two, sum_mul_sum, mul_sum]
          apply sum_congr rfl
          intro d _
          rw [mul_sum]

theorem selberg_normalized_diagonal_value (D : Finset ℕ) (m y : ℕ → ℝ) (G : ℝ)
    (gp : 0 < G) (tp : ∀ k ∈ D, 0 < (k.totient:ℝ))
    (mass : G = ∑ k ∈ D, m k^2/(k.totient:ℝ))
    (inv : ∀ k ∈ D, y k = m k/(G*(k.totient:ℝ))) :
    (∑ k ∈ D, (k.totient:ℝ)*(y k)^2) = 1/G := by
  calc
    _ = ∑ k ∈ D, (m k^2/(k.totient:ℝ))*(1/G^2) := by
      apply sum_congr rfl
      intro k hk
      rw [inv k hk]
      field_simp [gp.ne',(tp k hk).ne'] <;> ring
    _ = _ := by rw [← sum_mul,← mass]; field_simp [gp.ne'] <;> ring

end
end Erdos708
