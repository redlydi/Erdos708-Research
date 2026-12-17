import Erdos708.SlowActualFixedCSieve
import Erdos708.SlowActualInverseBanks
import Erdos708.SlowActualInverseRanks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Complex.ExponentialBounds

namespace Erdos708
open Finset Filter Real Asymptotics
open scoped Topology
noncomputable section

/-!
Source: `reports/03-transfer/erdos708-slow-density-and-fixed-gap.md`,
§10, (14), (15), and the bounded priced-rank consequence.

We use the existing relative sieve estimate only on the banks needed by
the finite exact comparison. At fixed c, ell = 1/(800 c) makes its
required quotient scale no larger than sqrt M on every retained profile.
This is not a general relative count at all lengths H >= M^(1/8).
The fixed-c and finite-size errors are separated and their limits are
taken in the original order. The remaining positive-density problem is
not concluded.
-/

/-- §10: the exact quotient on a retained profile is long enough
for the relative count needed in the original comparison (14). -/
theorem slow_fixed_c_inverse_long (M h : ℕ) (c : ℝ)
    (mp : 0 < M) (hp : 0 < h) (cp : 0 < c) (up : 0 < slowFixedCCutoff M c)
    (square : h^2 ≤ M) :
    exp (200*(1/(800*c))*log (slowFixedCCutoff M c:ℝ))^2 ≤ (M:ℝ)/h := by
  let U := slowFixedCCutoff M c
  have mr : (0:ℝ)<M := Nat.cast_pos.mpr mp
  have hr : (0:ℝ)<h := Nat.cast_pos.mpr hp
  have Ur : (0:ℝ)<U := Nat.cast_pos.mpr up
  have Ule : (U:ℝ) ≤ (M:ℝ)^c := Nat.floor_le (rpow_nonneg mr.le _)
  have Ul := log_le_log Ur Ule
  rw [log_rpow mr] at Ul
  have scaled := mul_le_mul_of_nonneg_left Ul (show 0 ≤ (400:ℝ)*(1/(800*c)) by positivity)
  have he : (400:ℝ)*(1/(800*c))*(c*log (M:ℝ)) = log (M:ℝ)/2 := by
    field_simp [cp.ne']
    <;> ring
  rw [he] at scaled
  have sq : (h:ℝ)^2 ≤ M := by exact_mod_cast square
  have hs : (h:ℝ) ≤ sqrt M := Real.le_sqrt_of_sq_le sq
  calc
    _ = exp (400*(1/(800*c))*log (U:ℝ)) := by
      rw [pow_two,← exp_add]
      congr 1
      ring
    _ ≤ exp (log (M:ℝ)/2) := exp_le_exp.mpr scaled
    _ = sqrt M := by rw [sqrt_eq_rpow,rpow_def_of_pos mr]; congr 1; ring
    _ ≤ _ := by
      apply (le_div_iff₀ hr).mpr
      exact (mul_le_mul_of_nonneg_left hs (sqrt_nonneg _)).trans_eq (by
        rw [← pow_two,sq_sqrt mr.le])

private theorem slow_fixed_c_inverse_ell (c : ℝ) (cp : 0 < c)
    (cs : c ≤ 1/16800) : 21 ≤ 1/(800*c) :=
  (le_div_iff₀ (by positivity)).mpr (by linarith only [cs])

private theorem slow_fixed_c_inverse_small (ell : ℝ) (el : 21 ≤ ell) :
    5*exp (9/10)*exp (-90*ell) ≤ 1/2 := by
  rw [mul_assoc,← exp_add]
  have e : (9/10:ℝ)-90*ell ≤ -10 := by linarith only [el]
  have p := exp_le_exp.mpr e
  have ten : (10:ℝ) ≤ exp 10 := by linarith only [add_one_le_exp (10:ℝ)]
  have en : exp (-10:ℝ) ≤ 1/10 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) ten
  exact (mul_le_mul_of_nonneg_left (by simpa only [sub_eq_add_neg, neg_mul] using p.trans en) (by norm_num : (0:ℝ)≤5)).trans_eq (by norm_num)

/-- §10 (14) with the actual fixed-c cutoff and explicit errors. This
specializes only the banks used by the source comparison. -/
theorem slow_eventual_fixed_c_inverse_global (c : ℝ) (cp : 0 < c)
    (cs : c ≤ 1/16800) :
    ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (A : Finset ℕ) (z : ℕ → ℝ),
      A ⊆ window 0 M → 2*A.card ≤ M → A.Nonempty →
      (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) →
      0 ≤ objective A (window s M) (slowActualLoad M z) →
      let U := slowFixedCCutoff M c
      let profile := slowActualProfile U
      let D := A.filter (fun a => (profile a)^2 ≤ M ∧
        ∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a)
      let P := (primesTo M).filter (fun p => U < p ∧ 0 < z p)
      let R := fun a => P.filter (· ∣ a)
      let q := fun a => ((R a).erase ((R a).sup id)).sup id
      let T := D.filter (fun a => slowActualLoad U z (profile a) < 1)
      let ε := 5*exp (9/10)*exp (-90*(1/(800*c)))
      let L := log (M:ℝ)/(2*log (U:ℝ))
      let budget := (A.card:ℝ)*(exp 1*8+log ((M:ℝ)/A.card))
      let loss := (M:ℝ)/U*(exp 1*8+log (U:ℝ)+1)+
        (M:ℝ)*exp (8*exp 1-L)*(L+1)
      objective A (window s M) (slowActualLoad M z) ≤ 2*(A.card:ℝ)+
        (∑ a ∈ T, if 2 ≤ (R a).card then max ((R a).sum z-z (q a)-1) 0 else 0)+
        8*ε*budget+loss := by
  let K : ℕ := ⌈exp (20:ℝ)⌉₊
  have large := ((tendsto_rpow_atTop cp).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).eventually_ge_atTop (K:ℝ)
  filter_upwards [large,eventually_ge_atTop (2:ℕ)] with M limit hm
  intro s A z src half ne price good
  let U := slowFixedCCutoff M c
  have mp : 0<M := by omega
  have mr : (0:ℝ)<M := Nat.cast_pos.mpr mp
  have coeff : c ≤ 1 := cs.trans (by norm_num)
  have um : U≤M := by
    have h := (Nat.floor_le (rpow_nonneg mr.le c)).trans
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤M by omega)) coeff)
    rw [rpow_one] at h
    exact_mod_cast h
  have kU : K≤U := Nat.le_floor limit
  have Uexp : exp (20:ℝ) ≤ (U:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr kU)
  have Ul := log_le_log (exp_pos _) Uexp
  rw [log_exp] at Ul
  have u2 : 2≤U := by
    have hr : (2:ℝ) ≤ U := by linarith only [Uexp,add_one_le_exp (20:ℝ)]
    exact_mod_cast hr
  have el := slow_fixed_c_inverse_ell c cp cs
  have h := slow_actual_inverse_global s M U A (1/(800*c)) z mp u2 um Ul el
    src half ne price good (slow_fixed_c_inverse_small _ el)
  apply h
  intro a ha
  have sq : (slowActualProfile U a)^2 ≤ M := (mem_filter.mp ha).2.1
  have aa : a ∈ A := (mem_filter.mp ha).1
  have pos : 0 < slowActualProfile U a := (slowActualProfile_spec U a (mem_Ioc.mp (src aa)).1).1
  exact slow_fixed_c_inverse_long M _ c mp pos cp (by omega) sq

private theorem slow_fixed_c_h_loss_mono (K X L : ℝ) (xn : 0 ≤ X) (xl : X ≤ L) :
    exp (K-L)*(L+1) ≤ exp (K-X)*(X+1) := by
  have tx : 0 ≤ L-X := sub_nonneg.mpr xl
  have v := mul_le_mul_of_nonneg_right (add_one_le_exp (L-X)) (show 0 ≤ X+1 by linarith)
  have w : L+1 ≤ exp (L-X)*(X+1) := by nlinarith only [v,mul_nonneg tx xn]
  calc
    _ ≤ exp (K-L)*(exp (L-X)*(X+1)) :=
      mul_le_mul_of_nonneg_left w (exp_pos _).le
    _ = _ := by
      rw [← mul_assoc,← exp_add]
      congr 2
      ring

/-- §10 (14) with the fixed-c and finite-size losses separated in
units of the source cardinality, at density at least ρ₀. -/
theorem slow_eventual_fixed_c_inverse_comparison (ρ₀ c : ℝ) (rp : 0 < ρ₀)
    (cp : 0 < c) (cs : c ≤ 1/16800) :
    ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (A : Finset ℕ) (z : ℕ → ℝ),
      A ⊆ window 0 M → 2*A.card ≤ M → A.Nonempty → ρ₀*(M:ℝ) ≤ A.card →
      (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) →
      0 ≤ objective A (window s M) (slowActualLoad M z) →
      let U := slowFixedCCutoff M c
      let profile := slowActualProfile U
      let D := A.filter (fun a => (profile a)^2 ≤ M ∧
        ∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a)
      let P := (primesTo M).filter (fun p => U < p ∧ 0 < z p)
      let R := fun a => P.filter (· ∣ a)
      let q := fun a => ((R a).erase ((R a).sup id)).sup id
      let T := D.filter (fun a => slowActualLoad U z (profile a) < 1)
      let ε := 5*exp (9/10)*exp (-90*(1/(800*c)))
      let X := 1/(2*c)
      let E := 8*ε*(exp 1*8+log (1/ρ₀)) + exp (8*exp 1-X)*(X+1)/ρ₀
      let small := (exp 1*8+log (U:ℝ)+1)/(ρ₀*U)
      objective A (window s M) (slowActualLoad M z) ≤ 2*(A.card:ℝ)+
        (∑ a ∈ T, if 2 ≤ (R a).card then max ((R a).sum z-z (q a)-1) 0 else 0)+
        (E+small)*A.card := by
  let K : ℕ := ⌈exp (20:ℝ)⌉₊
  have large := ((tendsto_rpow_atTop cp).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).eventually_ge_atTop (K:ℝ)
  filter_upwards [large,eventually_ge_atTop (2:ℕ),
    slow_eventual_fixed_c_inverse_global c cp cs] with M limit hm form
  intro s A z src half ne den price good U profile D P R q T ε X E small
  have mr : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have nr : (0:ℝ)<A.card := Nat.cast_pos.mpr (card_pos.mpr ne)
  have kU : K≤U := Nat.le_floor limit
  have Uexp : exp (20:ℝ) ≤ (U:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr kU)
  have Ur : (0:ℝ)<U := (exp_pos _).trans_le Uexp
  have Ul := log_le_log (exp_pos _) Uexp
  rw [log_exp] at Ul
  have lp : 0<log (U:ℝ) := by linarith only [Ul]
  have low : (M:ℝ)/A.card ≤ 1/ρ₀ := (div_le_div_iff₀ nr rp).mpr (by linarith only [den])
  have loglow := log_le_log (div_pos mr nr) low
  have uBound : (U:ℝ) ≤ (M:ℝ)^c := Nat.floor_le (rpow_nonneg mr.le _)
  have uLog := log_le_log Ur uBound
  rw [log_rpow mr] at uLog
  let L := log (M:ℝ)/(2*log (U:ℝ))
  have xL : X ≤ L := by
    change 1/(2*c) ≤ log (M:ℝ)/(2*log (U:ℝ))
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [uLog]
  have bound₂ := slow_fixed_c_h_loss_mono (8*exp 1) X L (by unfold X; positivity) xL
  have nM : (M:ℝ) ≤ (A.card:ℝ)/ρ₀ := (le_div_iff₀ rp).mpr (by linarith only [den])
  have first : (M:ℝ)/U*(exp 1*8+log (U:ℝ)+1) ≤ small*A.card := by
    have h := mul_le_mul_of_nonneg_right nM
      (show 0≤(exp 1*8+log (U:ℝ)+1)/(U:ℝ) by positivity)
    convert h using 1 <;> dsimp only [small] <;> ring
  have second : (M:ℝ)*exp (8*exp 1-L)*(L+1) ≤
      (exp (8*exp 1-X)*(X+1)/ρ₀)*A.card := by
    have p : 0≤X := by unfold X; positivity
    have nonneg : 0 ≤ exp (8*exp 1-L)*(L+1) := mul_nonneg (exp_pos _).le
      (by linarith only [xL,p])
    have h := mul_le_mul nM bound₂ nonneg (by positivity)
    convert h using 1 <;> ring
  have b : 8*ε*((A.card:ℝ)*(exp 1*8+log ((M:ℝ)/A.card))) ≤
      (8*ε*(exp 1*8+log (1/ρ₀)))*A.card := by
    have h := mul_le_mul_of_nonneg_left (add_le_add_left loglow (exp 1*8))
      (show 0≤8*ε*(A.card:ℝ) by unfold ε; positivity)
    convert h using 1 <;> ring
  have h := form s A z src half ne price good
  let base : ℝ := 2*(A.card:ℝ)+
    (∑ a ∈ T, if 2 ≤ (R a).card then max ((R a).sum z-z (q a)-1) 0 else 0)
  change objective A (window s M) (slowActualLoad M z) ≤ base+
    8*ε*((A.card:ℝ)*(exp 1*8+log ((M:ℝ)/A.card)))+
    ((M:ℝ)/U*(exp 1*8+log (U:ℝ)+1)+(M:ℝ)*exp (8*exp 1-L)*(L+1)) at h
  change _ ≤ base+(E+small)*A.card
  exact h.trans ((add_le_add (add_le_add_left b base) (add_le_add first second)).trans_eq (by unfold E; ring))


private theorem slow_fixed_c_first_loss_tendsto (c : ℝ) (cp : 0 < c) :
    Tendsto (fun M : ℕ => (8*exp 1+log (slowFixedCCutoff M c:ℝ)+1)/(slowFixedCCutoff M c:ℝ))
      atTop (𝓝 0) := by
  have U : Tendsto (fun M : ℕ => slowFixedCCutoff M c) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop cp).comp tendsto_natCast_atTop_atTop)
  have L : Tendsto (fun k : ℕ => log (k:ℝ)/(k:ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have C := tendsto_const_div_atTop_nhds_zero_nat (8*exp 1+1)
  have LC := (C.add L).comp U
  rw [zero_add] at LC
  refine LC.congr (fun M => ?_)
  dsimp only [Function.comp_apply]
  rw [← add_div]
  congr 1
  ring

private theorem slow_fixed_c_exp_budget_tendsto (ρ₀ : ℝ) :
    Tendsto (fun X : ℝ => 8*(5*exp (9/10)*exp (-(9/40:ℝ)*X))*
      (exp 1*8+log (1/ρ₀))+exp (8*exp 1-X)*(X+1)/ρ₀) atTop (𝓝 0) := by
  have linear : Tendsto (fun X : ℝ => -(9/40:ℝ)*X) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (by norm_num : (-(9/40:ℝ))<0)).mpr tendsto_id
  have decay := tendsto_exp_atBot.comp linear
  have cap := (decay.const_mul (8*(5*exp (9/10))*(exp 1*8+log (1/ρ₀))))
  have h1 := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h0 := tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have h := (h1.add h0).const_mul (exp (8*exp 1)/ρ₀)
  have result := cap.add h
  simp only [zero_add,mul_zero] at result
  refine result.congr (fun X => ?_)
  simp only [Function.comp_apply,pow_one,pow_zero,one_mul,sub_eq_add_neg, exp_add]
  ring

/-- §10 (14) with the two successive limits: at each density lower
bound, choose a fixed positive exponent first, then take M large. -/
theorem slow_fixed_c_inverse_comparison_eventual_error (ρ₀ η : ℝ)
    (rp : 0 < ρ₀) (ep : 0 < η) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
      ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (A : Finset ℕ) (z : ℕ → ℝ),
      A ⊆ window 0 M → 2*A.card ≤ M → A.Nonempty → ρ₀*(M:ℝ) ≤ A.card →
      (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) →
      0 ≤ objective A (window s M) (slowActualLoad M z) →
      let U := slowFixedCCutoff M c
      let profile := slowActualProfile U
      let D := A.filter (fun a => (profile a)^2 ≤ M ∧
        ∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a)
      let P := (primesTo M).filter (fun p => U < p ∧ 0 < z p)
      let R := fun a => P.filter (· ∣ a)
      let q := fun a => ((R a).erase ((R a).sup id)).sup id
      let T := D.filter (fun a => slowActualLoad U z (profile a) < 1)
      objective A (window s M) (slowActualLoad M z) ≤ 2*(A.card:ℝ)+
        (∑ a ∈ T, if 2 ≤ (R a).card then max ((R a).sum z-z (q a)-1) 0 else 0)+
        η*A.card := by
  have e := (slow_fixed_c_exp_budget_tendsto ρ₀).eventually (gt_mem_nhds (show 0<η/2 by positivity))
  obtain ⟨B,hB⟩ := eventually_atTop.mp e
  let T₀ := max 1 B
  have Tpos : 0<T₀ := zero_lt_one.trans_le (le_max_left _ _)
  let c₀ : ℝ := min (1/16800) (1/(2*T₀))
  refine ⟨c₀,by unfold c₀; positivity,?_⟩
  intro c cp cb
  have cs : c≤1/16800 := cb.trans (min_le_left _ _)
  have bt : T₀≤1/(2*c) := by
    have h := (le_div_iff₀ (show 0<2*T₀ by positivity)).mp (cb.trans (min_le_right _ _))
    exact (le_div_iff₀ (show 0<2*c by positivity)).mpr (by linarith only [h,show c*(2*T₀)=T₀*(2*c) by ring])
  have e₀ := hB (1/(2*c)) ((le_max_right _ _).trans bt)
  have first := (slow_fixed_c_first_loss_tendsto c cp).div_const ρ₀
  rw [zero_div] at first
  have small := first.eventually (gt_mem_nhds (show 0<η/2 by positivity))
  filter_upwards [slow_eventual_fixed_c_inverse_comparison ρ₀ c rp cp cs, small] with M paid hs
  intro s A z src half ne den price good U profile D P R q T
  have h := paid s A z src half ne den price good
  dsimp only at h
  refine h.trans ?_
  have exponent : (-(9/40:ℝ))*(1/(2*c)) = -90*(1/(800*c)) := by ring
  change 8*(5*exp (9/10)*exp (-(9/40:ℝ)*(1/(2*c))))*(exp 1*8+log (1/ρ₀))+
    exp (8*exp 1-1/(2*c))*(1/(2*c)+1)/ρ₀ < η/2 at e₀
  rw [exponent] at e₀
  change (8*exp 1+log (U:ℝ)+1)/(U:ℝ)/ρ₀ < η/2 at hs
  have eq : (8*exp 1+log (U:ℝ)+1)/(U:ℝ)/ρ₀ =
      (exp 1*8+log (U:ℝ)+1)/(ρ₀*U) := by ring
  rw [eq] at hs
  have hsum := mul_le_mul_of_nonneg_right (add_le_add e₀.le hs.le) (Nat.cast_nonneg (α:=ℝ) A.card)
  change _ ≤ 2*(A.card:ℝ)+
      (∑ a ∈ T, if 2 ≤ (R a).card then max ((R a).sum z-z (q a)-1) 0 else 0)+η*A.card
  nlinarith only [hsum]


/-- §10 (15) and its last paragraph: a fixed-gap witness, after the
actual repricing, must have intermediate reciprocal mass and positive
residual on a positive proportion of rows of bounded priced rank. -/
theorem slow_fixed_c_fixed_gap_necessary (ρ₀ ε : ℝ) (rp : 0 < ρ₀) (ep : 0 < ε) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ ∃ R : ℕ, 3≤R ∧
      ∃ c₀ : ℝ, 0<c₀ ∧ ∀ c : ℝ, 0<c → c≤c₀ →
      ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (A : Finset ℕ) (z : ℕ → ℝ),
      A ⊆ window 0 M → ρ₀*(M:ℝ) ≤ A.card → 2*A.card ≤ M →
      (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) →
      (2+ε)*(A.card:ℝ) ≤ objective A (window s M) (slowActualLoad M z) →
      let U := slowFixedCCutoff M c
      let C := slowDiffuseMean M.sqrt.sqrt.sqrt β z
      let zh := slowFixedGapPrices β C z
      let D := A.filter (fun a => (slowActualProfile U a)^2 ≤ M ∧
        ∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a)
      let T := D.filter (fun a => slowActualLoad U zh (slowActualProfile U a) < 1)
      let B := slowActualInverseRankRows M U R zh T
      (ε/4)*ρ₀ ≤ ∑ p ∈ (primesTo M).filter (fun p => U < p ∧ p^3 ≤ M), zh p/p ∧
        ε*(A.card:ℝ)/8 ≤ ∑ a ∈ B, slowActualInverseResidual M U zh a ∧
        ε/(8*(R:ℝ))*(A.card:ℝ) ≤ (B.card:ℝ) ∧ B.Nonempty := by
  obtain ⟨β,bp,bu,floor⟩ := slow_eventual_actual_capped_price_floor ρ₀ ε rp ep
  obtain ⟨R,R3,ranks⟩ := slow_actual_inverse_ranks_of_price_floor β ρ₀ ε bp rp ep
  obtain ⟨c₀,c0,comparison⟩ := slow_fixed_c_inverse_comparison_eventual_error ρ₀ (ε/8) rp (by positivity)
  refine ⟨β,bp,bu,R,R3,c₀,c0,?_⟩
  intro c cp cs
  filter_upwards [floor,comparison c cp cs,eventually_ge_atTop (1:ℕ)] with M floor comp m1
  intro s A z src den half price gap U C zh D T B
  have mp : 0<M := by omega
  have mr : (0:ℝ)<M := Nat.cast_pos.mpr mp
  have nr : (0:ℝ)<A.card := (mul_pos rp mr).trans_le den
  have ne : A.Nonempty := card_pos.mp (by exact_mod_cast nr)
  obtain ⟨_,_,prices,hgap,_,_⟩ := floor s A z src den half price gap
  have hp (p : ℕ) (h : p ∈ primesTo M) : 0≤zh p ∧ zh p≤1 := by
    rcases prices p h with zero | lim
    · change zh p = 0 at zero
      rw [zero]; norm_num
    · exact ⟨bp.le.trans lim.1,lim.2⟩
  have good : 0 ≤ objective A (window s M) (slowActualLoad M zh) :=
    (mul_nonneg (by positivity) nr.le).trans hgap
  have h := comp s A zh src half ne den hp good
  let amount := ∑ a ∈ T, slowActualInverseResidual M U zh a
  change objective A (window s M) (slowActualLoad M zh) ≤
    2*(A.card:ℝ)+amount+(ε/8)*A.card at h
  have enough : ε*(A.card:ℝ)/4 ≤ amount := by
    have e := mul_nonneg ep.le nr.le
    linarith only [hgap,h,e]
  have sub : T ⊆ A := (filter_subset _ _).trans (filter_subset _ _)
  have mass := slow_actual_inverse_residual_mass M U T zh (sub.trans src) hp
  change amount ≤ (M:ℝ)*(∑ p ∈ (primesTo M).filter (fun p => U < p ∧ p^3 ≤ M), zh p/p) at mass
  have hm := mul_le_mul_of_nonneg_left den (show 0≤ε/4 by positivity)
  have first : (ε/4)*ρ₀ ≤ ∑ p ∈ (primesTo M).filter (fun p => U < p ∧ p^3 ≤ M), zh p/p := by
    apply (mul_le_mul_left mr).mp
    linarith only [hm,enough,mass]
  exact ⟨first,(ranks M s U A T zh mp sub src den half prices good).2.2 enough⟩

end
end Erdos708
