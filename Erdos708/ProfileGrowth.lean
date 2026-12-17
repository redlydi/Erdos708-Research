import Erdos708.PrimeLog
import Erdos708.DivisorGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Erdos708
open Finset Filter Real
open scoped Topology
noncomputable section

/-- Uniform Euler-product subpower bound for a set of at most
(log M)^B primes. No restriction on the magnitude of those primes.
The proof splits at (log M)^B rather than using an nth-prime bound. -/
theorem profile_euler_subpower (B σ δ : ℝ)
    (Bp : 0<B) (sp : 0<σ) (s1 : σ<1) (gap : B*(1-σ)<1) (dp : 0<δ) :
    ∀ᶠ M : ℕ in atTop, ∀ S : Finset ℕ, (∀ p∈S,p.Prime) →
      (S.card:ℝ)≤(log (M:ℝ))^B →
      (∏ p∈S,(1-(p:ℝ)^(-σ))⁻¹)≤(M:ℝ)^δ := by
  classical
  let a := B*(1-σ)
  let ρ := (1-a)/2
  have ap : 0<a := mul_pos Bp (sub_pos.mpr s1)
  have rp : 0<ρ := by dsimp [ρ,a]; linarith only [gap]
  have gp : 0<1-a-ρ := by dsimp [ρ,a]; linarith only [gap]
  have l2 : 0<log (2:ℝ) := log_pos (by norm_num)
  have l4 : 0≤log (4:ℝ) := log_nonneg (by norm_num)
  let C := (1-(2:ℝ)^(-σ))⁻¹
  have w2 : (2:ℝ)^(-σ)<1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) sp)
  have Cp : 0<C := inv_pos.mpr (sub_pos.mpr w2)
  let K0 := (B/ρ+log 4)/log 2+1
  have K0p : 0<K0 := by dsimp [K0]; positivity
  let K := C*K0
  have Kp : 0<K := mul_pos Cp K0p
  have logt : Tendsto (fun M : ℕ=>log (M:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have powt : Tendsto (fun M : ℕ=>(log (M:ℝ))^(1-a-ρ)) atTop atTop :=
    (_root_.tendsto_rpow_atTop gp).comp logt
  filter_upwards [eventually_ge_atTop (2:ℕ),logt.eventually_ge_atTop 1,
    powt.eventually_ge_atTop (K/δ)] with M hm ht hk
  intro S prime size
  let t := log (M:ℝ)
  let Y := t^B
  let w := fun p : ℕ=>(p:ℝ)^(-σ)
  have Mp : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have tp : 0<t := zero_lt_one.trans_le ht
  have Y1 : 1≤Y := Real.one_le_rpow ht Bp.le
  have Yp : 0<Y := zero_lt_one.trans_le Y1
  have wp (p : ℕ) (hp : p∈S) : 0<w p :=
    Real.rpow_pos_of_pos (by exact_mod_cast (prime p hp).pos) _
  have wb (p : ℕ) (hp : p∈S) : w p≤(2:ℝ)^(-σ) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num)
      (by exact_mod_cast (prime p hp).two_le) (by linarith)
  have wlt (p : ℕ) (hp : p∈S) : w p<1 := (wb p hp).trans_lt w2
  let L := S.filter (fun p : ℕ=>(p:ℝ)≤Y)
  let H := S.filter (fun p : ℕ=>¬(p:ℝ)≤Y)
  let N := ⌊Y⌋₊
  have Np : 0<N := by
    have h : 1≤N := Nat.le_floor (by simpa using Y1)
    omega
  have Nreal : (0:ℝ)<N := by exact_mod_cast Np
  have subset : L⊆primesTo N := by
    intro p hp
    obtain ⟨ps,pl⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor pl)),prime p ps⟩
  have logsum : (∑ p∈L,1/(p:ℝ))≤(log Y+log 4)/log 2 := by
    have h : (∑ p∈L, log p / p)≤primeLogSum N :=
      sum_le_sum_of_subset_of_nonneg subset
        (fun p _ _=>div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _))
    have term : log 2*(∑ p∈L,1/(p:ℝ))≤∑ p∈L,log p/p := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      have pp : (2:ℝ)≤p := by exact_mod_cast (prime p (mem_filter.mp hp).1).two_le
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (log_le_log (by norm_num) pp) (Nat.cast_nonneg _)
    have est := (prime_log_estimate N Np).2
    have ln : log (N:ℝ)≤log Y := log_le_log Nreal (Nat.floor_le Yp.le)
    apply (le_div_iff₀ l2).mpr
    linarith only [h,term,est,ln]
  have small : (∑ p∈L,w p)≤Y^(1-σ)*(∑ p∈L,1/(p:ℝ)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨ps,pl⟩ := mem_filter.mp hp
    have pp : (0:ℝ)<p := by exact_mod_cast (prime p ps).pos
    have eq : w p=(p:ℝ)^(1-σ)/p := by
      dsimp [w]
      calc
        _ = (p:ℝ)^((1-σ)-1) := by congr 1; ring
        _ = _ := by rw [Real.rpow_sub pp,Real.rpow_one]
    rw [eq,mul_one_div]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow pp.le pl (by linarith)) pp.le
  have large : (∑ p∈H,w p)≤Y^(1-σ) := by
    have card : (H.card:ℝ)≤Y := by
      have h : (H.card:ℝ)≤S.card := by exact_mod_cast (card_filter_le S (fun p : ℕ=>¬(p:ℝ)≤Y))
      exact h.trans size
    calc
      _ ≤ ∑ _p∈H,Y^(-σ) := sum_le_sum fun p hp=>
        Real.rpow_le_rpow_of_nonpos Yp (le_of_lt (lt_of_not_ge (mem_filter.mp hp).2))
          (by linarith)
      _ = (H.card:ℝ)*Y^(-σ) := by simp
      _ ≤ Y*Y^(-σ) := mul_le_mul_of_nonneg_right card (Real.rpow_nonneg Yp.le _)
      _ = Y^(1-σ) := by rw [show (1-σ:ℝ)=1+(-σ) by ring,Real.rpow_add Yp,Real.rpow_one]
  have all : (∑ p∈S,w p)≤Y^(1-σ)*((log Y+log 4)/log 2+1) := by
    have eq : (∑ p∈L,w p)+(∑ p∈H,w p)=∑ p∈S,w p :=
      sum_filter_add_sum_filter_not S (fun p : ℕ=>(p:ℝ)≤Y) w
    have h := mul_le_mul_of_nonneg_left logsum (Real.rpow_nonneg Yp.le (1-σ))
    rw [← eq]
    nlinarith only [small,large,h]
  have el (p : ℕ) (hp : p∈S) : log ((1-w p)⁻¹)≤C*w p := by
    have den : 0<1-w p := sub_pos.mpr (wlt p hp)
    have z := log_le_sub_one_of_pos (inv_pos.mpr den)
    have eq : (1-w p)⁻¹-1=w p/(1-w p) := by
      field_simp [den.ne'] <;> ring
    rw [eq] at z
    refine z.trans ?_
    have inv : (1-w p)⁻¹≤C :=
      inv_anti₀ (sub_pos.mpr w2) (by linarith only [wb p hp])
    rw [div_eq_mul_inv,mul_comm (w p)]
    exact mul_le_mul_of_nonneg_right inv (wp p hp).le
  let E := ∏ p∈S,(1-w p)⁻¹
  have Ep : 0<E := prod_pos fun p hp=>inv_pos.mpr (sub_pos.mpr (wlt p hp))
  have logE : log E≤C*(∑ p∈S,w p) := by
    dsimp [E]
    rw [Real.log_prod _ _ (fun p hp=>(inv_pos.mpr (sub_pos.mpr (wlt p hp))).ne'),mul_sum]
    exact sum_le_sum el
  have tr1 : 1≤t^ρ := Real.one_le_rpow ht rp.le
  have logtBound : log t≤t^ρ/ρ := by
    have h := log_le_sub_one_of_pos (Real.rpow_pos_of_pos tp ρ)
    rw [Real.log_rpow tp] at h
    apply (le_div_iff₀ rp).mpr
    nlinarith only [h]
  have logYBound : log Y≤(B/ρ)*t^ρ := by
    dsimp [Y]
    rw [Real.log_rpow tp]
    exact (mul_le_mul_of_nonneg_left logtBound Bp.le).trans_eq (by ring)
  have factor : (log Y+log 4)/log 2+1≤K0*t^ρ := by
    have l4b : log 4 ≤ log 4*t^ρ := by simpa using mul_le_mul_of_nonneg_left tr1 l4
    have h := add_le_add logYBound l4b
    have h' := div_le_div_of_nonneg_right h l2.le
    dsimp [K0]
    calc
      _ ≤ ((B/ρ)*t^ρ+log 4*t^ρ)/log 2+t^ρ := add_le_add h' tr1
      _ = _ := by ring
  have yp : Y^(1-σ)=t^a := by
    dsimp [Y,a]
    rw [Real.rpow_mul tp.le]
  have upper : log E≤K*t^(a+ρ) := by
    calc
      _ ≤ C*(∑ p∈S,w p) := logE
      _ ≤ C*(Y^(1-σ)*((log Y+log 4)/log 2+1)) := mul_le_mul_of_nonneg_left all Cp.le
      _ ≤ C*(Y^(1-σ)*(K0*t^ρ)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left factor (Real.rpow_nonneg Yp.le _)) Cp.le
      _ = _ := by rw [yp,Real.rpow_add tp]; dsimp [K]; ring
  have finish : K*t^(a+ρ)≤δ*t := by
    have h := (div_le_iff₀ dp).mp hk
    calc
      _ ≤ (t^(1-a-ρ)*δ)*t^(a+ρ) := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg tp.le _)
      _ = δ*(t^(1-a-ρ)*t^(a+ρ)) := by ring
      _ = _ := by rw [← Real.rpow_add tp,show 1-a-ρ+(a+ρ)=1 by ring,Real.rpow_one]
  have logBound : log E≤log ((M:ℝ)^δ) := by
    rw [Real.log_rpow Mp]
    exact upper.trans (by simpa [t,mul_comm] using finish)
  exact (log_le_log_iff Ep (Real.rpow_pos_of_pos Mp δ)).mp logBound

/-- A uniform subpower bound on divisor counts below M, obtained from
the previously verified integer-power divisor estimate. -/
theorem profile_divisor_subpower (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ d : ℕ, 0<d → d≤M →
      (d.divisors.card:ℝ)≤(M:ℝ)^ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have kpos : 0<k := by
    have h : 0<(k:ℝ) := (by positivity : 0<1/ε).trans hk
    exact_mod_cast h
  have gap : 0<ε*(k:ℝ)-1 := by
    have h := (div_lt_iff₀ ep).mp hk
    nlinarith only [h]
  let C : ℕ := (k^k)^(2^k)
  have t : Tendsto (fun M : ℕ=>(M:ℝ)^(ε*(k:ℝ)-1)) atTop atTop :=
    (_root_.tendsto_rpow_atTop gap).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ),t.eventually_ge_atTop (C:ℝ)] with M hm hM
  intro d dp dm
  have Mp : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have h := divisor_count_power_bound d k dp kpos
  have hr : (d.divisors.card:ℝ)^k≤(C:ℝ)*(d:ℝ) := by exact_mod_cast h
  have bound : (d.divisors.card:ℝ)^k≤((M:ℝ)^ε)^k := by
    calc
      _ ≤ (C:ℝ)*(d:ℝ) := hr
      _ ≤ (C:ℝ)*(M:ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast dm) (Nat.cast_nonneg _)
      _ ≤ (M:ℝ)^(ε*(k:ℝ)-1)*(M:ℝ) := mul_le_mul_of_nonneg_right hM Mp.le
      _ = (M:ℝ)^(ε*(k:ℝ)-1)*(M:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add Mp,show ε*(k:ℝ)-1+1=ε*(k:ℝ) by ring,
          Real.rpow_mul_natCast Mp.le]
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.rpow_nonneg Mp.le _) kpos.ne').mp bound

/-- Powers of the logarithm are uniformly smaller than any positive
power of M, as required for the cardinality and final correction. -/
theorem profile_log_subpower (B ε : ℝ) (ep : 0<ε) :
    ∀ᶠ M : ℕ in atTop, (log (M:ℝ))^B≤(M:ℝ)^ε := by
  have h := (isLittleO_log_rpow_rpow_atTop B ep).bound (show (0:ℝ)<1 by norm_num)
  have ht : Tendsto (fun M : ℕ=>(M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually h,eventually_ge_atTop (1:ℕ)] with M hM hm
  have mp : (0:ℝ)≤M := Nat.cast_nonneg _
  have logp : 0≤log (M:ℝ) := log_nonneg (by exact_mod_cast hm)
  simpa [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg logp B),
    abs_of_nonneg (Real.rpow_nonneg mp ε)] using hM

end
end Erdos708
