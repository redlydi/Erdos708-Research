import Erdos708.ProfileMatching
import Erdos708.ProfileGrowth
import Erdos708.Cubic

namespace Erdos708
open Finset Filter Real
open scoped Topology
noncomputable section

set_option maxHeartbeats 3000000 in
/-- Theorem 5 of interval transport, with the exact quantifier order:
for every fixed B and error exponent, the same threshold works for all
sets of primes and all positive shifts. -/
theorem interval_profile_loss_uniform (B ε : ℝ) (B1 : 1≤B) (ep : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ S : Finset ℕ, (∀ p∈S,p.Prime) →
      (S.card:ℝ)≤(log (M:ℝ))^B → ∀ s : ℕ,
        (intervalProfileLoss S M s:ℝ)≤(M:ℝ)^(1-1/B+ε) := by
  let δ := min (ε/8) (1/(4*B))
  let σ := 1-1/B+δ
  have Bp : 0<B := zero_lt_one.trans_le B1
  have dp : 0<δ := lt_min (by positivity) (by positivity)
  have de : δ≤ε/8 := min_le_left _ _
  have dB : δ≤1/(4*B) := min_le_right _ _
  have iB : 1/B≤1 := (div_le_one Bp).mpr B1
  have jB : 0<1/B := by positivity
  have s0 : 0<σ := by dsimp [σ]; linarith only [iB,dp]
  have dsmall : δ≤(1/B)/4 := dB.trans_eq (by field_simp [Bp.ne'] <;> ring)
  have s1 : σ<1 := by dsimp [σ]; linarith only [dsmall,jB]
  have gap : B*(1-σ)<1 := by
    have eq : B*(1-σ)=1-B*δ := by
      dsimp [σ]
      field_simp [Bp.ne'] <;> ring
    rw [eq]
    linarith only [mul_pos Bp dp]
  have grow : Tendsto (fun M : ℕ=>(M:ℝ)^δ) atTop atTop :=
    (_root_.tendsto_rpow_atTop dp).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),
    profile_euler_subpower B σ δ Bp s0 s1 gap dp,
    profile_divisor_subpower δ dp,profile_log_subpower B δ dp,
    grow.eventually_ge_atTop 4] with M hm euler divs logsize big
  intro S prime size s
  let y := (M:ℝ)^δ
  let D := profileSmoothPrefix S M
  have mp : 0<M := by omega
  have Mp : (0:ℝ)<M := by exact_mod_cast mp
  have M1 : (1:ℝ)≤M := by exact_mod_cast (show 1≤M by omega)
  have yp : 0<y := Real.rpow_pos_of_pos Mp _
  have y1 : 1≤y := by linarith only [big]
  have sc : (S.card:ℝ)≤y := size.trans logsize
  have db (d : ℕ) (hd : d∈D) : (d.divisors.card:ℝ)≤y :=
    divs d (mem_Icc.mp (mem_filter.mp hd).1).1 (mem_Icc.mp (mem_filter.mp hd).1).2
  have smooth : (D.card:ℝ)≤(M:ℝ)^(σ+δ) := by
    have h := profile_smooth_rankin S M σ mp s0 prime
    calc
      _ ≤ (M:ℝ)^σ * ∏ p∈S,(1-(p:ℝ)^(-σ))⁻¹ := h
      _ ≤ (M:ℝ)^σ*(M:ℝ)^δ := mul_le_mul_of_nonneg_left (euler S prime size) (by positivity)
      _ = _ := (Real.rpow_add Mp _ _).symm
  have loss := interval_profile_loss_smooth_bound S M s mp prime y yp.le db
  have small : y+(S.card:ℝ)*(1+2*y^2)≤y^4 := by
    have h := mul_le_mul_of_nonneg_right sc (show 0≤1+2*y^2 by positivity)
    have y2 : y≤y^3 := by
      have q := mul_le_mul_of_nonneg_right y1 yp.le
      have r := mul_le_mul_of_nonneg_right q yp.le
      nlinarith only [q,r,yp.le]
    calc
      _ ≤ y+y*(1+2*y^2) := add_le_add_left h _
      _ ≤ 4*y^3 := by nlinarith only [y2]
      _ ≤ _ := by
        have z := mul_le_mul_of_nonneg_right big (pow_nonneg yp.le 3)
        nlinarith only [z]
  have correction : (intervalProfileLoss S M s:ℝ)≤(M:ℝ)^(σ+δ+4*δ) := by
    calc
      _ ≤ (D.card:ℝ)*(y+(S.card:ℝ)*(1+2*y^2)) := loss
      _ ≤ (D.card:ℝ)*y^4 := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _)
      _ ≤ (M:ℝ)^(σ+δ)*y^4 := mul_le_mul_of_nonneg_right smooth (by positivity)
      _ = _ := by
        have eq : y^4=(M:ℝ)^(4*δ) := by
          dsimp [y]
          rw [← Real.rpow_mul_natCast Mp.le]
          congr 1
          push_cast
          ring
        rw [eq,← Real.rpow_add Mp]
  refine correction.trans (Real.rpow_le_rpow_of_exponent_le M1 ?_)
  dsimp [σ]
  linarith only [de,ep]

/-- The logarithmic number of profiles times their discrepancy is
smaller than any prescribed positive multiple of M^α above the
exponent boundary of Theorem 5. -/
theorem interval_profile_correction_uniform (B α ε : ℝ) (B1 : 1≤B)
    (gap : 1-1/B<α) (ep : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ S : Finset ℕ, (∀ p∈S,p.Prime) →
      (S.card:ℝ)≤(log (M:ℝ))^B → ∀ s : ℕ,
        ((S.card-1:ℕ):ℝ)*(intervalProfileLoss S M s:ℝ)≤ε*(M:ℝ)^α := by
  let δ := (α-(1-1/B))/4
  have dp : 0<δ := by dsimp [δ]; linarith only [gap]
  let β := 1-1/B+2*δ
  have bp : 0<α-β := by dsimp [β,δ]; linarith only [gap]
  have grow : Tendsto (fun M : ℕ=>(M:ℝ)^(α-β)) atTop atTop :=
    (_root_.tendsto_rpow_atTop bp).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ),
    interval_profile_loss_uniform B δ B1 dp,profile_log_subpower B δ dp,
    grow.eventually_ge_atTop (1/ε)] with M hm loss logsize big
  intro S prime size s
  have Mp : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have sc : ((S.card-1:ℕ):ℝ)≤(M:ℝ)^δ :=
    (by exact_mod_cast Nat.sub_le S.card 1 : ((S.card-1:ℕ):ℝ)≤S.card).trans (size.trans logsize)
  have h := loss S prime size s
  have first :
      ((S.card-1:ℕ):ℝ)*(intervalProfileLoss S M s:ℝ)≤(M:ℝ)^β := by
    calc
      _ ≤ (M:ℝ)^δ*(M:ℝ)^(1-1/B+δ) :=
        mul_le_mul sc h (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [← Real.rpow_add Mp]; congr 1; dsimp [β]; ring
  have scale : 1≤ε*(M:ℝ)^(α-β) := by
    have h := (div_le_iff₀ ep).mp big
    nlinarith only [h]
  calc
    _ ≤ (M:ℝ)^β := first
    _ = (M:ℝ)^β*1 := by ring
    _ ≤ (M:ℝ)^β*(ε*(M:ℝ)^(α-β)) :=
      mul_le_mul_of_nonneg_left scale (by positivity)
    _ = _ := by
      rw [show (M:ℝ)^β*(ε*(M:ℝ)^(α-β))=ε*((M:ℝ)^β*(M:ℝ)^(α-β)) by ring,
        ← Real.rpow_add Mp,show β+(α-β)=α by ring]

/-- The density-dependent assertion of Corollary 6.1. The residual
external-support tolerance η is explicit, so a uniform o(n) can be
substituted without changing the threshold quantifiers. -/
theorem tau_le_profile_dense (B α η ε : ℝ) (B1 : 1≤B)
    (gap : 1-1/B<α) (e0 : 0≤η) (ep : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A S : Finset ℕ, ∀ s : ℕ,
      (∀ a∈A,0<a ∧ a≤M) → (∀ p∈S,p.Prime) →
      (S.card:ℝ)≤(log (M:ℝ))^B → (M:ℝ)^α≤A.card →
      (∑ a∈A,((a.primeFactors\S).card:ℝ))≤(1+η)*(A.card:ℝ) →
      (tau A (window s M):ℝ)≤(2+η+ε)*(A.card:ℝ) := by
  filter_upwards [interval_profile_correction_uniform B α ε B1 gap ep] with M corr
  intro A S s bounds prime size density residual
  have h := tau_le_profile_transport A S M s bounds
  have hr : (tau A (window s M):ℝ)≤
      ((A.filter (fun a=>(a.primeFactors∩S).Nonempty)).card:ℝ)+
      (∑ a∈A,((a.primeFactors\S).card:ℝ))+
        ((S.card-1:ℕ):ℝ)*(intervalProfileLoss S M s:ℝ) := by exact_mod_cast h
  have active : ((A.filter (fun a=>(a.primeFactors∩S).Nonempty)).card:ℝ)≤A.card := by
    exact_mod_cast card_filter_le A (fun a=>(a.primeFactors∩S).Nonempty)
  have last := (corr S prime size s).trans (mul_le_mul_of_nonneg_left density ep.le)
  linarith only [hr,active,residual,last]

/-- Corollary 6.1 in its full range B<3/2, including B<1. The cube
case is handled by the already checked covering theorem, not by an
extra density assumption. -/
theorem tau_le_profile_corollary (B η ε : ℝ) (Bmax : B<3/2)
    (e0 : 0≤η) (ep : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A S : Finset ℕ, ∀ s : ℕ,
      A.Nonempty → (∀ a∈A,0<a ∧ a≤M) → (∀ p∈S,p.Prime) →
      (S.card:ℝ)≤(log (M:ℝ))^B →
      (∑ a∈A,((a.primeFactors\S).card:ℝ))≤(1+η)*(A.card:ℝ) →
      (tau A (window s M):ℝ)≤(2+η+ε)*(A.card:ℝ) := by
  let B' := max B 1
  have B1 : 1≤B' := le_max_right _ _
  have Bp : 0<B' := zero_lt_one.trans_le B1
  have Bsmall : B'<3/2 := max_lt Bmax (by norm_num)
  have gap : 1-1/B'<1/3 := by
    have h : (2/3:ℝ)<1/B' := (lt_div_iff₀ Bp).mpr (by linarith only [Bsmall])
    linarith only [h]
  have logt : Tendsto (fun M : ℕ=>log (M:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ),logt.eventually_ge_atTop 1,
    interval_profile_correction_uniform B' (1/3) (ε/2) B1 gap (by positivity)] with M hm logM corr
  intro A S s ne bounds prime size residual
  by_cases cube : (2*A.card-1)^3≤M
  · have h := tau_le_two_sub_one_of_cube A M s ne bounds cube
    have h' : (tau A (window s M):ℝ)≤2*(A.card:ℝ) := by
      exact_mod_cast h.trans (Nat.sub_le _ _)
    nlinarith only [h',mul_nonneg e0 (Nat.cast_nonneg A.card),
      mul_nonneg ep.le (Nat.cast_nonneg A.card)]
  have size' : (S.card:ℝ)≤(log (M:ℝ))^B' :=
    size.trans (Real.rpow_le_rpow_of_exponent_le logM (le_max_left B (1:ℝ)))
  have Mp : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have nc : (M:ℝ)≤(2*(A.card:ℝ))^3 := by
    have h : M≤(2*A.card)^3 := (lt_of_not_ge cube).le.trans
      (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    exact_mod_cast h
  have density : (M:ℝ)^(1/3:ℝ)≤2*(A.card:ℝ) := by
    have h := Real.rpow_le_rpow Mp.le nc (by norm_num : 0≤(1/3:ℝ))
    have eq : ((2*(A.card:ℝ))^3)^(1/3:ℝ)=2*(A.card:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
      norm_num
    rwa [eq] at h
  have h := tau_le_profile_transport A S M s bounds
  have hr : (tau A (window s M):ℝ)≤
      ((A.filter (fun a=>(a.primeFactors∩S).Nonempty)).card:ℝ)+
      (∑ a∈A,((a.primeFactors\S).card:ℝ))+
        ((S.card-1:ℕ):ℝ)*(intervalProfileLoss S M s:ℝ) := by exact_mod_cast h
  have active : ((A.filter (fun a=>(a.primeFactors∩S).Nonempty)).card:ℝ)≤A.card := by
    exact_mod_cast card_filter_le A (fun a=>(a.primeFactors∩S).Nonempty)
  have last := (corr S prime size' s).trans (mul_le_mul_of_nonneg_left density (by positivity : 0≤ε/2))
  linarith only [hr,active,residual,last]

end
end Erdos708
