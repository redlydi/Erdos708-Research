import Erdos708.CappedActualPoolExtractionRank

namespace Erdos708
open Finset Real
noncomputable section

/-- At the source's lower slice threshold the one-extra-prime term
takes only a fixed fraction of the primary moment. -/
theorem capped_prime_pool_extra_moment_small (U k : ℕ) (a : ℝ)
    (hu : 0<U) (hk : 4≤k) (cubic : (k:ℝ)^3/U≤a) (a32 : a≤1/32) :
    (a+1/(U:ℝ))^(k+1) ≤ (1/8)*a^k := by
  have up : (0:ℝ)<U := Nat.cast_pos.mpr hu
  have k4 : (4:ℝ)≤k := by exact_mod_cast hk
  have kp : (0:ℝ)<k := (by norm_num : (0:ℝ)<4).trans_le k4
  have ap : 0<a := (div_pos (pow_pos kp _) up).trans_le cubic
  let x := 1/((U:ℝ)*a)
  have x0 : 0≤x := by dsimp [x]; positivity
  have cap := (div_le_iff₀ up).mp cubic
  have kcube : (k:ℝ)≤(k:ℝ)^3 := by
    have le := one_le_pow₀ (show (1:ℝ)≤k by linarith only [k4]) (n:=2)
    nlinarith only [mul_le_mul_of_nonneg_left le kp.le]
  have kBound : (k:ℝ)*x≤1/16 := by
    dsimp [x]
    rw [mul_one_div]
    apply (div_le_div_iff₀ (mul_pos up ap) (by norm_num : (0:ℝ)<16)).mpr
    have ksq : (16:ℝ)≤(k:ℝ)^2 := by nlinarith only [k4,sq_nonneg ((k:ℝ)-4)]
    nlinarith only [cap,mul_le_mul_of_nonneg_right ksq kp.le]
  have rec : 1/(U:ℝ)≤a := by
    apply (div_le_iff₀ up).mpr
    exact (show (1:ℝ)≤k by linarith only [k4]).trans (kcube.trans cap)
  have h := pow_le_pow_left₀ (show 0≤1+x by positivity) (by simpa only [add_comm] using add_one_le_exp x : 1+x≤exp x) k
  rw [← exp_nat_mul] at h
  have ex : exp ((k:ℝ)*x) ≤ 2 := (exp_le_exp.mpr kBound).trans
    ((exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ)≤1/16) (by norm_num)).trans (by norm_num))
  have eq : a+1/(U:ℝ)=(1+x)*a := by dsimp [x]; field_simp [up.ne',ap.ne']; ring
  calc
    _ = (a+1/(U:ℝ)) * ((1+x)^k*a^k) := by
      conv_lhs => rw [pow_succ',eq,mul_pow,← eq]
    _ ≤ (a+1/(U:ℝ)) * (2*a^k) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h.trans ex) (pow_nonneg ap.le _))
        (by positivity)
    _ ≤ (1/8)*a^k := by
      have m := mul_le_mul_of_nonneg_right (show (a+1/(U:ℝ))*2≤1/8 by linarith only [rec,a32])
        (pow_nonneg ap.le k)
      simpa only [mul_assoc] using m

/-- The selected pool produces at least half the main term in a
shifted window, less the exact two floor-error contributions. -/
theorem capped_prime_pool_slice_positive_rank
    (P : Finset ℕ) (s M U k : ℕ) (a X : ℝ)
    (hu : 0<U) (hk : 4≤k) (cubic : (k:ℝ)^3/U≤a) (a32 : a≤1/32)
    (hp : ∀ p ∈ P, p.Prime ∧ U<p) (mass : a≤reciprocalMass P)
    (hX : 0≤X)
    (cap : ∀ j ∈ ({k,k+1}:Finset ℕ), ∀ D ∈ P.powersetCard j, ((D.prod id:ℕ):ℝ)≤X) :
    ∃ Q⊆P, a≤reciprocalMass Q ∧ reciprocalMass Q≤a+1/(U:ℝ) ∧
      (1/2)*((M:ℝ)*a^k/(k.factorial:ℝ))-(k+2:ℝ)*X
        ≤ (((window s M).filter (fun b => (Q.filter (·∣b)).card=k)).card:ℝ) := by
  have k4 : (4:ℝ)≤k := by exact_mod_cast hk
  have kp : (0:ℝ)<k := (by norm_num : (0:ℝ)<4).trans_le k4
  have an : 0≤a := (by positivity : 0≤(k:ℝ)^3/U).trans cubic
  have f : (0:ℝ)<k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have rec : 1/(k:ℝ)≤1/4 :=
    one_div_le_one_div_of_le (by norm_num) k4
  obtain ⟨Q,sub,lo,hi,est⟩ := capped_prime_pool_slice_rank_lower
    P s M U k a X hu (by omega) cubic hp mass hX cap
  have ex := capped_prime_pool_extra_moment_small U k a hu hk cubic a32
  have leNorm {x y : ℝ} (le : x≤y) :
      (M:ℝ)*x/(k.factorial:ℝ) ≤ (M:ℝ)*y/(k.factorial:ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)) f.le
  let T := (M:ℝ)*a^k/(k.factorial:ℝ)
  let L := (M:ℝ)*((1-1/(k:ℝ))*a^k)/(k.factorial:ℝ)
  let H := (M:ℝ)*(a+1/(U:ℝ))^(k+1)/(k.factorial:ℝ)
  have low : (3/4)*T≤L :=
    (by simpa only [T,L,mul_div_assoc,mul_left_comm (↑M:ℝ)] using
      leNorm (mul_le_mul_of_nonneg_right (show (3/4:ℝ)≤1-1/(k:ℝ) by linarith only [rec])
        (pow_nonneg an k)))
  have high : H≤(1/8)*T := by
    simpa only [T,H,mul_div_assoc,mul_left_comm (↑M:ℝ)] using leNorm ex
  have Tf : 0≤T := by dsimp [T]; positivity
  have eq : (k+1:ℝ)*((M:ℝ)*(a+1/(U:ℝ))^(k+1)/((k+1).factorial:ℝ)+X)
       = H+(k+1:ℝ)*X := by
    rw [mul_add,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    dsimp [H]
    simp only [← mul_div_assoc]
    field_simp [f.ne',show (k:ℝ)+1≠0 by positivity]; ring
  rw [eq] at est
  change L-X-(H+(k+1:ℝ)*X)≤_ at est
  exact ⟨Q,sub,lo,hi,(show (1/2)*T-(k+2:ℝ)*X≤L-X-(H+(k+1:ℝ)*X) by
    nlinarith only [low,high,Tf]).trans est⟩

end
end Erdos708
