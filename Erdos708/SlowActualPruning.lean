import Erdos708.SlowActualBudgets
import Erdos708.SlowActualPools

namespace Erdos708
open Finset Filter
noncomputable section

/-!
Source: `reports/03-transfer/erdos708-slow-density-and-fixed-gap.md`,
§5. Apply the first dyadic pruning to the actual retained source at full
capped price, using the initial entropy penalty and the actual rank bound.
-/

private theorem slow_actual_dyadic_strip_bound (x : ℝ) (R : ℕ)
    (x1 : 1 ≤ x) (rank : (R:ℝ) ≤ (Real.exp x)^3) :
    (Nat.log 2 R:ℝ)+1 ≤ (3/Real.log 2+1)*x := by
  have lp : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have logs : (Nat.log 2 R:ℝ)*Real.log 2 ≤ 3*x := by
    by_cases rp : R = 0
    · subst R
      simp only [Nat.log_zero_right,Nat.cast_zero,zero_mul]
      linarith only [x1]
    have bound : (2:ℝ)^Nat.log 2 R ≤ (Real.exp x)^3 :=
      (by exact_mod_cast Nat.pow_log_le_self 2 rp).trans rank
    have h := Real.log_le_log (by positivity : (0:ℝ) < 2^Nat.log 2 R) bound
    simpa only [Real.log_pow,Real.log_exp,Nat.cast_ofNat] using h
  have scaled := (le_div_iff₀ lp).mpr logs
  calc
    (Nat.log 2 R:ℝ)+1 ≤ (3*x)/Real.log 2+1 := add_le_add_right scaled 1
    _ ≤ (3*x)/Real.log 2+x := add_le_add_left x1 _
    _ = _ := by ring

/-- §5 first pruning: every actual overloaded source class above the
total-rank cutoff has negligible full capped price, uniformly in shifts. -/
theorem slow_eventual_actual_total_rank_price
    (δ ε : ℝ) (dp : 0 < δ) (du : δ ≤ 1) (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (s M : ℕ) (A T : Finset ℕ) (z : ℕ → ℝ),
      1 < M → A ⊆ window 0 M → 2*A.card ≤ M → A.Nonempty → T ⊆ A →
      Real.exp x-1 = Real.log ((M:ℝ)/A.card) →
      Real.exp x-1 ≤ 2*Real.log (Real.log (M:ℝ)) →
      (∀ p, 0 ≤ z p) → (∀ p ∈ primesTo M, z p ≤ 1) →
      0 ≤ objective A (window s M) (slowActualLoad M z) →
      let B := Real.exp x
      let U := ⌊Real.exp (Real.log (M:ℝ)/B^3)⌋₊
      let Q := (primesTo M).filter (fun p => U < p)
      reciprocalMass Q ≤ 5*x →
      (∀ a ∈ T,
        slowActualLoad U z (slowActualProfile U a) < 1 ∧
        (∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a) ∧
        2+δ < slowActualLoad M z a ∧
        C*x ≤ ((Q.filter (· ∣ a/slowActualProfile U a)).card:ℝ)) →
      (∑ a ∈ T, slowActualLoad M z a) ≤ ε*(A.card:ℝ) := by
  classical
  obtain ⟨C,K,cp,kp,prune⟩ := slow_actual_dyadic_rank_price δ 5 dp du (by norm_num)
  let q := (δ/4/(1+δ/4))*δ/(128*K)
  let H := 2*(Real.exp 1*8+1)*(3/Real.log 2+1)
  have qp : 0 < q := by dsimp [q]; positivity
  have log2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hp : 0 < H := by dsimp [H]; positivity
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [slow_eventual_actual_source_cutoff,
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop (H/(q*ε))] with x scales x1 xe
  intro s M A T z mp src half ne sub deficit range zn zu good B U Q mass data
  obtain ⟨um,hu,ul⟩ := scales M mp range
  have xp : 0 < x := by linarith only [x1]
  have Bp : 0 < B := Real.exp_pos _
  have B1 : 1 ≤ B := Real.one_le_exp xp.le
  have xB : x ≤ B := by linarith only [Real.add_one_le_exp x]
  have price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1 := fun p pm => ⟨zn p,zu p pm⟩
  let R := ⌊B^3⌋₊
  let θ := δ/(128*B^3)
  let n := (A.card:ℝ)
  let Z := slowActualLoad M z
  let penalty := ∑ b ∈ (window s M).filter
    (fun b => slowActualLoad U z (slowActualProfile U b) < 1), max (Z b-1) 0
  have nn : 0 ≤ n := Nat.cast_nonneg _
  have pn : 0 ≤ penalty := sum_nonneg fun _ _ => le_max_right _ _
  have retained (a : ℕ) (at' : a ∈ T) :
      let h := slowActualProfile U a
      let S := Q.filter (· ∣ a/h)
      slowActualLoad U z h < 1 ∧ 2*C*Real.log B ≤ S.card ∧ S.card ≤ R ∧
      2+δ < slowActualLoad U z h+S.sum z ∧
      (θ*S.card ≤ δ/64 ∨ ∀ p ∈ S, θ ≤ z p) ∧ Z a ≤ 1+B^3 := by
    intro h S
    obtain ⟨unsat,sf,over,rank⟩ := data a at'
    obtain ⟨_,full,load⟩ := slow_actual_retained_external_data M a x z
      mp (src (sub at')) price um sf
    have sumBound : S.sum z ≤ (S.card:ℝ) := by
      calc
        _ ≤ ∑ _p ∈ S, (1:ℝ) := sum_le_sum fun p ps =>
          zu p (mem_filter.mp (mem_filter.mp ps).1).1
        _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one]
    have small : θ*S.card ≤ δ/64 := by
      calc
        θ*S.card ≤ θ*B^3 := mul_le_mul_of_nonneg_left full (by dsimp [θ]; positivity)
        _ = δ/128 := by dsimp [θ]; field_simp [Bp.ne'] <;> ring
        _ ≤ δ/64 := by linarith only [dp]
    have count : S.card ≤ R := Nat.le_floor full
    refine ⟨unsat,?_,count,?_,Or.inl small,?_⟩
    · simpa only [B,Real.log_exp,mul_assoc] using rank
    · rwa [load] at over
    · change Z a = slowActualLoad U z h+S.sum z at load
      linarith only [load,sumBound,full,unsat]
  have bound := prune B θ (1+B^3) s M U R Q T z Bp
    (by simpa only [B,Real.log_exp] using x1) (by dsimp [θ]; positivity)
    (by positivity) (by simpa only [B,Real.log_exp] using mass)
    hu um ul (Subset.refl Q) zn price (sub.trans src) retained
  have coeff : (δ/4/(1+δ/4))*(B^12/K)*θ = q*B^9 := by
    dsimp [θ,q]
    field_simp [Bp.ne',kp.ne',(by positivity : (0:ℝ) < 1+δ/4).ne'] <;> ring
  rw [coeff] at bound
  have budget : penalty ≤ n*(Real.exp 1*8+B-1) := by
    have retention := slow_actual_source_retention s M U A z (by omega)
      (by omega) ul src half ne price good
    have target := retention.2.2
    have partial : penalty ≤ ∑ b ∈ window s M, max (Z b-1) 0 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => le_max_right _ _)
    exact partial.trans (by simpa only [← deficit,add_sub_assoc] using target)
  have budget' : penalty ≤ (Real.exp 1*8+1)*n*B := by
    have cmp : Real.exp 1*8+B-1 ≤ (Real.exp 1*8+1)*B := by
      nlinarith only [B1,Real.exp_pos (1:ℝ)]
    exact budget.trans (by nlinarith only [mul_le_mul_of_nonneg_left cmp nn])
  have strips := slow_actual_dyadic_strip_bound x R x1 (Nat.floor_le (by positivity))
  have oneB : 1+B^3 ≤ 2*B^3 := by linarith only [one_le_pow₀ B1 (n:=3)]
  have comparison : (1+B^3)*penalty*((Nat.log 2 R:ℝ)+1) ≤ H*n*B^5 := by
    calc
      _ ≤ (2*B^3)*((Real.exp 1*8+1)*n*B)*((3/Real.log 2+1)*x) :=
        mul_le_mul (mul_le_mul oneB budget' pn (by positivity)) strips
          (by positivity) (by positivity)
      _ = H*n*B^4*x := by dsimp [H]; ring
      _ ≤ H*n*B^4*B := mul_le_mul_of_nonneg_left xB (by positivity)
      _ = _ := by ring
  have small : H ≤ q*ε*B := by
    have lower := (div_le_iff₀ (mul_pos qp ep)).mp (xe.trans xB)
    linarith only [lower]
  have gain : H*n*B^5 ≤ (q*B^9)*(ε*n) := by
    calc
      _ ≤ (q*ε*B)*n*B^5 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right small nn) (by positivity)
      _ = q*ε*n*B^6 := by ring
      _ ≤ q*ε*n*B^9 := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ B1 (by decide : 6 ≤ 9)) (by positivity)
      _ = _ := by ring
  exact (mul_le_mul_left (mul_pos qp (pow_pos Bp 9))).mp
    (bound.trans (comparison.trans gain))

end
end Erdos708
