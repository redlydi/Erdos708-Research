import Erdos708.CappedActualLowRank
import Erdos708.SlowParameterBudgets

namespace Erdos708
open Finset Real
noncomputable section

/-- §7: the actual low-rank source count at an anchor with quotient
length at least (M^{1/15}), normalized to the bank sieve density. -/
theorem capped_actual_low_rank_cofactor_normalized
    (A : Finset ℕ) (P : Finset (ℕ×ℕ)) (M h d U r : ℕ) (V : ℝ)
    (mp : 1<M) (hp : 0<h) (dp : 0<d) (hu : 2≤U) (rp : 0<r)
    (long : (M:ℝ)^(1/15:ℝ) ≤ (M:ℝ)/↑(h*d))
    (room : 2 ≤ log (M:ℝ)/(30*(r:ℝ)))
    (logU : log (U:ℝ)≤V)
    (pr : ∀ p ∈ P, p.1.Prime ∧ 0<p.2)
    (src : A⊆window 0 M)
    (fac : ∀ a ∈ A, h*d ∣ a ∧ ∃ D : Finset (ℕ×ℕ),
      D⊆P ∧ D.card≤r ∧ D.prod cappedActualAtomValue=a/(h*d)) :
    let L := log (M:ℝ)
    let H := (M:ℝ)/↑(h*d)
    let Pu := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
    let μ := ∑ p ∈ P, 1/(cappedActualAtomValue p:ℝ)
    let K := 6+2*log 4+16/log 2
    let C := exp (1+log 4/log 2-log (log 2)+2/log 2)
    (A.card:ℝ)≤C*(V/L)*(30+60*(r:ℝ)*(1+μ)^r*K*exp 1)*(H*Pu) := by
  intro L H Pu μ K C
  have mr : (0:ℝ)<M := Nat.cast_pos.mpr (by omega)
  have Lp : 0<L := log_pos (by exact_mod_cast mp)
  have hp0 : 0<H := (rpow_pos_of_pos mr _).trans_le long
  have jpos : (0:ℝ)<↑(h*d) := by exact_mod_cast Nat.mul_pos hp dp
  have rr : (0:ℝ)<r := Nat.cast_pos.mpr rp
  have lun : 0<log (U:ℝ) := log_pos (by exact_mod_cast (show 1<U by omega))
  have Vp : 0<V := lun.trans_le logU
  have C0 : 0<C := exp_pos _
  have Mn : 0≤μ := sum_nonneg (fun _ _ => by positivity)
  have K0 : 0≤K := by
    have l2 : 0<log (2:ℝ) := log_pos (by norm_num)
    have l4 : 0<log (4:ℝ) := log_pos (by norm_num)
    dsimp [K]
    positivity
  let L' := (2/5:ℝ)*L
  let B := ⌊exp (L'/12)⌋₊
  let Z := ⌊exp (L'/(12*(r:ℝ)))⌋₊
  have L'room : 2≤L'/(12*(r:ℝ)) := by
    convert room using 1
    dsimp [L']
    ring
  have L'long : exp (L'/6)≤H := by
    rw [show L'/6=log (M:ℝ)*(1/15) by dsimp [L',L]; ring,← rpow_def_of_pos mr]
    exact long
  obtain ⟨z,zr,lz,sB⟩ := slow_low_rank_integer_cutoffs L' H r rp L'room L'long
  have lZ : L/(60*(r:ℝ)) ≤ log (Z:ℝ) := by
    convert lz using 1
    dsimp [L']
    ring
  have zlog : 0<log (Z:ℝ) := log_pos (by simpa only [Nat.cast_one] using (Nat.cast_lt.mpr (show 1<Z from z) : ((1:ℕ):ℝ)<(Z:ℝ)))
  have ZL : (L/log (Z:ℝ))≤60*(r:ℝ) := (div_le_iff₀ zlog).mpr
    (by simpa only [mul_comm] using (div_le_iff₀ (show 0<60*(r:ℝ) by positivity)).mp lZ)
  have hdiv : ((M/(h*d):ℕ):ℝ)≤H := by
    apply (le_div_iff₀ jpos).mpr
    exact_mod_cast Nat.div_mul_le_self M (h*d)
  have est := capped_actual_low_rank_cofactor_count A P M h d B Z r hp dp z zr pr src fac
  change (A.card:ℝ)≤B+(1+μ)^r*(K*((M/(h*d):ℕ):ℝ)/log Z)*exp 1 at est
  have Bsmall : (B:ℝ)≤exp (-L/30)*H := by
    convert sB using 2
    dsimp [L']
    ring
  have EL : L*exp (-L/30)≤30 := by
    rw [show -L/30= -(L/30) by ring,exp_neg,← div_eq_mul_inv]
    apply (div_le_iff₀ (exp_pos _)).mpr
    linarith only [add_one_le_exp (L/30)]
  have mu : 1≤(C*Pu)*V := by
    have m := prime_mertens_product_lower U hu
    change 1/log (U:ℝ)≤C*Pu at m
    exact ((div_le_iff₀ lun).mp m).trans
      (mul_le_mul_of_nonneg_left logU ((one_div_pos.mpr lun).le.trans m))
  let W := (1+μ)^r*K*exp 1
  have Wn : 0≤W := by dsimp [W]; positivity
  have raw : (A.card:ℝ)≤H*(exp (-L/30)+W/log Z) := calc
    _ ≤ B+(1+μ)^r*(K*((M/(h*d):ℕ):ℝ)/log Z)*exp 1 := est
    _ ≤ exp (-L/30)*H+(1+μ)^r*(K*H/log Z)*exp 1 := add_le_add Bsmall
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv K0) zlog.le)
        (by positivity)) (exp_pos _).le)
    _ = _ := by dsimp [W]; ring
  have re : H*(exp (-L/30)+W/log Z)≤(H/L)*(30+60*(r:ℝ)*W) := calc
    _ = H/L*(L*exp (-L/30)+(L/log Z)*W) := by field_simp [Lp.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add EL (mul_le_mul_of_nonneg_right ZL Wn))
      (div_nonneg hp0.le Lp.le)
  refine raw.trans (re.trans ?_)
  have facn : 0≤(H/L)*(30+60*(r:ℝ)*W) := by positivity
  have w := mul_le_mul_of_nonneg_left mu facn
  rw [mul_one] at w
  refine w.trans_eq ?_
  dsimp only [W]
  ring

end
end Erdos708
