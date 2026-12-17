import Erdos708.AnchorSieve
import Erdos708.AnchorFamilies

namespace Erdos708
open Finset
noncomputable section

theorem selberg_window_floor_error (s H d : ℕ) (dp : 0 < d) :
    |(countLevel (window s H) d:ℝ)-(H:ℝ)/d| ≤ 1 := by
  have dr : (0:ℝ)<d := by exact_mod_cast dp
  have ⟨lo,hi⟩ := countLevel_window_error s H d dp
  have fl : (↑(H/d) : ℝ) ≤ (H : ℝ)/d :=
    (le_div_iff₀ dr).mpr (by exact_mod_cast Nat.div_mul_le_self H d)
  have fu : (H : ℝ)/d < ↑(H/d) + 1 := by
    apply (div_lt_iff₀ dr).mpr
    exact_mod_cast (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self (H/d))
  have lr : (↑(H/d) : ℝ) ≤ ↑(countLevel (window s H) d) := by exact_mod_cast lo
  have hr : (↑(countLevel (window s H) d) : ℝ) ≤ ↑(H/d) + 1 := by exact_mod_cast hi
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem selberg_square_upper (s H R : ℕ) (P : Finset ℕ) (w : ℕ → ℝ)
    (one : 1 ≤ R) (wone : w 1 = 1)
    (support : ∀ d ∈ Icc 2 R, ∃ p ∈ P, p ∣ d)
    (cap : ∀ d ∈ Icc 1 R, |w d| ≤ (d:ℝ)) :
    ((siftRows (window s H) P).card:ℝ) ≤
      (H:ℝ)*(∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R, w d*w e/((d.lcm e:ℕ):ℝ))+
        (R:ℝ)^4 := by
  classical
  let D := Icc 1 R
  let I := window s H
  let f := fun b d => if d ∣ b then w d else 0
  let z := fun b => ∑ d ∈ D, f b d
  have rough (b : ℕ) (hb : b ∈ siftRows I P) : z b = 1 := by
    have clean := (mem_filter.mp hb).2
    have m : 1 ∈ D := mem_Icc.mpr ⟨le_rfl,one⟩
    have e : z b = f b 1 := by
      apply sum_eq_single 1
      · intro d hd ne
        have dd := mem_Icc.mp hd
        have h2 : d ∈ Icc 2 R := mem_Icc.mpr ⟨by omega,dd.2⟩
        obtain ⟨p,hp,pd⟩ := support d h2
        have nd : ¬d ∣ b := fun dv => clean p hp (pd.trans dv)
        simp [f,nd]
      · intro n
        exact False.elim (n m)
    simpa [f,wone] using e
  have lower : ((siftRows I P).card:ℝ) ≤ ∑ b ∈ I, (z b)^2 := by
    have eq : (∑ b ∈ siftRows I P, (z b)^2) = ((siftRows I P).card:ℝ) := by
      calc
        _ = ∑ b ∈ siftRows I P, (1:ℝ) := sum_congr rfl fun b hb => by rw [rough b hb]; norm_num
        _ = _ := by simp
    rw [← eq]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun b _ _ => sq_nonneg _)
  have expand : (∑ b ∈ I, (z b)^2) =
      ∑ d ∈ D, ∑ e ∈ D, w d*w e*(countLevel I (d.lcm e):ℝ) := by
    simp only [z,pow_two,sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro d hd
    rw [sum_comm]
    apply sum_congr rfl
    intro e he
    have eq (b : ℕ) : f b d*f b e =
        if d.lcm e ∣ b then w d*w e else 0 := by
      by_cases p : d ∣ b <;> by_cases q : e ∣ b <;>
        simp [f,p,q,Nat.lcm_dvd_iff]
    simp_rw [eq]
    rw [← sum_filter]
    simp [countLevel,mul_comm]
  have point (d : ℕ) (hd : d ∈ D) (e : ℕ) (he : e ∈ D) :
      w d*w e*(countLevel I (d.lcm e):ℝ) ≤
        (H:ℝ)*(w d*w e/((d.lcm e:ℕ):ℝ))+|w d| * |w e| := by
    have dp : 0 < d := (mem_Icc.mp hd).1
    have ep : 0 < e := (mem_Icc.mp he).1
    have err := selberg_window_floor_error s H (d.lcm e)
      (Nat.pos_of_ne_zero (Nat.lcm_ne_zero dp.ne' ep.ne'))
    have h := le_abs_self (w d*w e*((countLevel I (d.lcm e):ℝ)-(H:ℝ)/d.lcm e))
    rw [abs_mul,abs_mul (w d) (w e)] at h
    have u := h.trans (mul_le_mul_of_nonneg_left err (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
    rw [mul_one] at u
    dsimp [I] at u ⊢
    simp only [div_eq_mul_inv] at u ⊢
    nlinarith only [u]
  have bound := sum_le_sum (fun d hd => sum_le_sum (point d hd))
  simp only [sum_add_distrib,← mul_sum] at bound
  have err : (∑ d ∈ D, |w d|) ≤ (R:ℝ)^2 := by
    have h := sum_le_sum (fun d (hd : d ∈ D) =>
      (cap d hd).trans (show (d:ℝ) ≤ (R:ℝ) by exact_mod_cast (mem_Icc.mp hd).2))
    simpa [D,Nat.card_Icc,pow_two] using h
  have err2 : (∑ d ∈ D, ∑ e ∈ D, |w d| * |w e|) ≤ (R:ℝ)^4 := by
    simp only [← mul_sum,← sum_mul]
    have t := pow_le_pow_left₀ (sum_nonneg fun d hd => abs_nonneg (w d)) err 2
    rw [← pow_two]
    exact t.trans_eq (by ring)
  rw [expand] at lower
  simp only [← mul_sum] at err2
  dsimp [I,D] at lower bound err2 ⊢
  linarith only [lower,bound,err2]

theorem anchor_exact_profile_quotient (s M h d : ℕ) (P : Finset ℕ)
    (hp : 0 < h) (dp : 0 < d)
    (prime : ∀ p ∈ P, p.Prime) (free : ∀ p ∈ P, ¬p ∣ d) :
    ((window s M).filter (fun b => h*d ∣ b ∧ ∀ p ∈ P, ¬ p ∣ b/h)).card =
      (siftRows (Ioc (s/(h*d)) ((s+M)/(h*d))) P).card := by
  classical
  let k := h*d
  have kp : 0 < k := Nat.mul_pos hp dp
  symm
  apply card_bij (fun v _ => v*k)
  · intro v hv
    obtain ⟨vi,clean⟩ := mem_filter.mp hv
    obtain ⟨lo,up⟩ := mem_Ioc.mp vi
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul kp).mp lo,
      (Nat.le_div_iff_mul_le kp).mp up⟩,dvd_mul_left _ _,?_⟩
    have e : v*k/h = v*d := by
      rw [show v*k=v*d*h by dsimp [k]; ring,Nat.mul_div_cancel _ hp]
    rw [e]
    intro p pP pd
    rcases (prime p pP).dvd_mul.mp pd with x|x
    · exact clean p pP x
    · exact free p pP x
  · intro v _ w _ eq
    exact Nat.eq_of_mul_eq_mul_right kp eq
  · intro b hb
    obtain ⟨bi,div,clean⟩ := mem_filter.mp hb
    obtain ⟨lo,up⟩ := mem_Ioc.mp bi
    have div' : k ∣ b := div
    have eq := Nat.div_mul_cancel div'
    refine ⟨b/k,mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,?_⟩,eq⟩
    · apply (Nat.div_lt_iff_lt_mul kp).mpr
      rwa [eq]
    · apply (Nat.le_div_iff_mul_le kp).mpr
      rwa [eq]
    · intro p pP pd
      apply clean p pP
      have e : b/h = (b/k)*d := by
        conv_lhs => rw [← eq]
        rw [show b/k*k=b/k*d*h by dsimp [k]; ring,Nat.mul_div_cancel _ hp]
      rw [e]
      exact pd.trans (dvd_mul_right _ _)

theorem atom_exact_quotient_bank (s M k : ℕ) (P : Finset ℕ) (kp : 0 < k) :
    ((window s M).filter (fun b => k ∣ b ∧ k.Coprime (b/k) ∧
      ∀ p ∈ P, ¬ p ∣ b/k)).card =
      (siftRows (Ioc (s/k) ((s+M)/k)) (k.primeFactors ∪ P)).card := by
  classical
  symm
  apply card_bij (fun v _ => v*k)
  · intro v hv
    obtain ⟨vi,clean⟩ := mem_filter.mp hv
    obtain ⟨lo,up⟩ := mem_Ioc.mp vi
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul kp).mp lo,
      (Nat.le_div_iff_mul_le kp).mp up⟩,dvd_mul_left _ _,?_⟩
    rw [Nat.mul_div_cancel _ kp]
    constructor
    · by_contra h
      obtain ⟨p,pp,pk,pv⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      exact clean p (mem_union_left _ (Nat.mem_primeFactors.mpr ⟨pp,pk,kp.ne'⟩)) pv
    · intro p hp
      exact clean p (mem_union_right _ hp)
  · intro v _ w _ eq
    exact Nat.eq_of_mul_eq_mul_right kp eq
  · intro b hb
    obtain ⟨bi,div,cop,clean⟩ := mem_filter.mp hb
    obtain ⟨lo,up⟩ := mem_Ioc.mp bi
    have eq := Nat.div_mul_cancel div
    refine ⟨b/k,mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,?_⟩,eq⟩
    · apply (Nat.div_lt_iff_lt_mul kp).mpr
      rwa [eq]
    · apply (Nat.le_div_iff_mul_le kp).mpr
      rwa [eq]
    · intro p hp pd
      rcases mem_union.mp hp with hp|hp
      · exact (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
          (cop.of_dvd_left (Nat.dvd_of_mem_primeFactors hp)) pd
      · exact clean p hp pd

end
end Erdos708
