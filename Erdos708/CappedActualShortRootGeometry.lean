import Erdos708.CappedActualRootGeometry

namespace Erdos708
open Finset Real
noncomputable section

/-- §7: two compatible, common-root bank labels with a short
intersection have coprime products after the exact root is removed. -/
theorem capped_short_common_root_coprime (N : ℝ) (q u v U : ℕ)
    (qp : 0<q) (up : 0<u) (vp : 0<v)
    (u2 : (q:ℝ)*(u:ℝ)^2≤N) (v2 : (q:ℝ)*(v:ℝ)^2≤N)
    (exterior : ∀ p : ℕ, p.Prime → p∣u → U<p)
    (short : N/((q:ℝ)*(u.lcm v:ℕ))<(U:ℝ)) :
    u.Coprime v := by
  have qr : (0:ℝ)<q := Nat.cast_pos.mpr qp
  have ur : (0:ℝ)<u := Nat.cast_pos.mpr up
  have vr : (0:ℝ)<v := Nat.cast_pos.mpr vp
  have uv : (q:ℝ)*(u:ℝ)*(v:ℝ)≤N := by
    rcases le_total (u:ℝ) (v:ℝ) with h|h
    · have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h qr.le) vr.le
      nlinarith only [h',v2]
    · have h' := mul_le_mul_of_nonneg_left h (show 0≤(q:ℝ)*u by positivity)
      nlinarith only [h',u2]
  have gl : (u.lcm v:ℝ)*(u.gcd v:ℝ)=(u:ℝ)*(v:ℝ) := by
    exact_mod_cast (mul_comm _ _).trans (Nat.gcd_mul_lcm u v)
  have lr : 0<(q:ℝ)*(u.lcm v:ℕ) := mul_pos qr
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero up.ne' vp.ne')))
  have le : (u.gcd v:ℝ) ≤ N/((q:ℝ)*(u.lcm v:ℕ)) := by
    apply (le_div_iff₀ lr).mpr
    calc
      _ = (q:ℝ)*((u.lcm v:ℝ)*(u.gcd v:ℝ)) := by ring
      _ ≤ _ := by rw [gl]; simpa only [mul_assoc] using uv
  by_contra nf
  have gn : u.gcd v≠1 := nf
  obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd gn
  have pu := exterior p pp (pd.trans (Nat.gcd_dvd_left u v))
  have gd : 0<u.gcd v := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left up.ne')
  have pu := pu.trans_le (Nat.le_of_dvd gd pd)
  have gu : u.gcd v<U := by exact_mod_cast le.trans_lt short
  omega

/-- With the compatible intersection arithmetic reduced to the
coprime case, the complementary label belongs to a dyadic product
band and is larger than sqrt(N/q)/U. -/
theorem capped_short_common_root_complement_band
    (N : ℝ) (q u v U i : ℕ)
    (Np : 0<N) (qp : 0<q) (up : 0<u) (vp : 0<v) (Up : 0<U)
    (u2 : (q:ℝ)*(u:ℝ)^2≤N) (cop : u.Coprime v)
    (short : N/((q:ℝ)*(u.lcm v:ℕ))<(U:ℝ))
    (blo : (2:ℝ)^i≤N/((q:ℝ)*(u.lcm v:ℕ)))
    (bhi : N/((q:ℝ)*(u.lcm v:ℕ))<(2:ℝ)^(i+1)) :
    let T := sqrt (N/q)
    let X := N/((q:ℝ)*(u:ℝ)*2^(i+1))
    T/(U:ℝ)<(v:ℝ) ∧ X<(v:ℝ) ∧ (v:ℝ)≤2*X := by
  intro T X
  have qr : (0:ℝ)<q := Nat.cast_pos.mpr qp
  have ur : (0:ℝ)<u := Nat.cast_pos.mpr up
  have vr : (0:ℝ)<v := Nat.cast_pos.mpr vp
  have Ur : (0:ℝ)<U := Nat.cast_pos.mpr Up
  have H0 : 0<(q:ℝ)*(u:ℝ)*(v:ℝ) := by positivity
  have eq : (q:ℝ)*(u.lcm v:ℕ)=(q:ℝ)*(u:ℝ)*(v:ℝ) := by
    rw [cop.lcm_eq_mul,Nat.cast_mul,mul_assoc]
  rw [eq] at short blo bhi
  have ss := (div_lt_iff₀ H0).mp short
  have lo := (le_div_iff₀ H0).mp blo
  have hi := (div_lt_iff₀ H0).mp bhi
  have Tp : 0<T := sqrt_pos.2 (div_pos Np qr)
  have uT : (u:ℝ)≤T := le_sqrt_of_sq_le ((le_div_iff₀ qr).mpr (by simpa only [mul_comm] using u2))
  have T2 : T^2 = N/q := sq_sqrt (div_nonneg Np.le qr.le)
  have Nt : N=(q:ℝ)*T^2 := by rw [T2]; field_simp [qr.ne']
  have vu : T/(U:ℝ)<(v:ℝ) := by
    apply (div_lt_iff₀ Ur).mpr
    have mul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left uT qr.le) (show 0≤(v:ℝ)*U by positivity)
    rw [Nt] at ss
    have st : (q:ℝ)*T^2<(q:ℝ)*T*((v:ℝ)*U) := by nlinarith only [mul,ss]
    apply lt_of_mul_lt_mul_left (a := (q:ℝ)*T) _ (by positivity)
    nlinarith only [st]
  refine ⟨vu,?_,?_⟩
  · apply (div_lt_iff₀ (show 0<(q:ℝ)*(u:ℝ)*2^(i+1) by positivity)).mpr
    nlinarith only [hi]
  · have e : 2*X=N/((q:ℝ)*(u:ℝ)*2^i) := by
      dsimp [X]
      rw [pow_succ]
      field_simp [qr.ne',ur.ne',show (2:ℝ)^i≠0 by positivity]; ring
    rw [e]
    apply (le_div_iff₀ (show 0<(q:ℝ)*(u:ℝ)*2^i by positivity)).mpr
    nlinarith only [lo]

end
end Erdos708
