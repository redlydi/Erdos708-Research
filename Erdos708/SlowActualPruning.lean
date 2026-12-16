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
    have power : (2:ℝ)^Nat.log 2 R ≤ (R:ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 rp
    have bound : (2:ℝ)^Nat.log 2 R ≤ (Real.exp x)^3 := power.trans rank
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
    have retention := slow_actual_source_retention s M U A z (Nat.zero_lt_of_lt mp)
      (lt_of_lt_of_le (by decide : 0 < 2) hu) ul src half ne price good
    have target := retention.2.2
    have restricted : penalty ≤ ∑ b ∈ window s M, max (Z b-1) 0 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => le_max_right _ _)
    exact restricted.trans (by simpa only [← deficit,add_sub_assoc] using target)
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

/-- §5 second pruning: use the improved actual penalty budget to remove
large significant rank at full source price, retaining arbitrary targets. -/
theorem slow_eventual_actual_significant_rank_price
    (C₀ K₀ δ ε : ℝ) (c1 : 1 ≤ C₀) (k0 : 0 < K₀)
    (dp : 0 < δ) (du : δ ≤ 1) (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (s M : ℕ) (A T : Finset ℕ) (z : ℕ → ℝ),
      1 < M → A ⊆ window 0 M → T ⊆ A →
      Real.exp x-1 ≤ 2*Real.log (Real.log (M:ℝ)) →
      (∀ p, 0 ≤ z p) → (∀ p ∈ primesTo M, z p ≤ 1) →
      let U := ⌊Real.exp (Real.log (M:ℝ)/(Real.exp x)^3)⌋₊
      let Q := (primesTo M).filter (fun p => U < p)
      let P := Q.filter (fun p => 1/x^2 < z p)
      reciprocalMass P ≤ C₀*Real.log x →
      (∑ b ∈ (window s M).filter
        (fun b => slowActualLoad U z (slowActualProfile U b) < 1),
          max (slowActualLoad M z b-1) 0) ≤ K₀*(A.card:ℝ)*x →
      (∀ a ∈ T,
        let h := slowActualProfile U a
        let S := P.filter (· ∣ a/h)
        slowActualLoad U z h < 1 ∧
        (∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a) ∧
        ((Q.filter (· ∣ a/h)).card:ℝ) ≤ C₀*x ∧
        2+δ < slowActualLoad U z h+S.sum z ∧ C*Real.log x ≤ S.card) →
      (∑ a ∈ T, slowActualLoad M z a) ≤ ε*(A.card:ℝ) := by
  classical
  have cn : 0 ≤ C₀ := by linarith only [c1]
  obtain ⟨C,K,cp,kp,prune⟩ := slow_actual_dyadic_rank_price δ C₀ dp du cn
  let q := (δ/4/(1+δ/4))/K
  let H := (C₀+1)*K₀*(3/Real.log 2+1)
  have qp : 0 < q := by dsimp [q]; positivity
  have log2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hp : 0 < H := by dsimp [H]; positivity
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [slow_eventual_actual_source_cutoff,
    eventually_ge_atTop (Real.exp 1),eventually_ge_atTop C₀,
    eventually_ge_atTop (H/(q*ε))] with x scales xe xc small
  intro s M A T z mp src sub range zn zu U Q P mass budget data
  obtain ⟨um,hu,ul⟩ := scales M mp range
  have xp : 0 < x := (Real.exp_pos _).trans_le xe
  have logx : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) xe
    simpa only [Real.log_exp] using h
  have x1 : 1 ≤ x := by linarith only [xc,c1]
  have logxx : Real.log x ≤ x := by linarith only [Real.log_le_sub_one_of_pos xp]
  let R := ⌊C₀*x⌋₊
  let θ := 1/x^2
  let n := (A.card:ℝ)
  let Z := slowActualLoad M z
  let penalty := ∑ b ∈ (window s M).filter
    (fun b => slowActualLoad U z (slowActualProfile U b) < 1), max (Z b-1) 0
  have nn : 0 ≤ n := Nat.cast_nonneg _
  have pn : 0 ≤ penalty := sum_nonneg fun _ _ => le_max_right _ _
  have price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1 := fun p pm => ⟨zn p,zu p pm⟩
  have ps : P ⊆ Q := filter_subset _ _
  have retained (a : ℕ) (at' : a ∈ T) :
      let h := slowActualProfile U a
      let S := P.filter (· ∣ a/h)
      slowActualLoad U z h < 1 ∧ 2*C*Real.log x ≤ S.card ∧ S.card ≤ R ∧
      2+δ < slowActualLoad U z h+S.sum z ∧
      (θ*S.card ≤ δ/64 ∨ ∀ p ∈ S, θ ≤ z p) ∧ Z a ≤ 1+C₀*x := by
    intro h S
    obtain ⟨unsat,sf,total,over,rank⟩ := data a at'
    have incl : S ⊆ Q.filter (· ∣ a/h) := by
      intro p pq
      exact mem_filter.mpr ⟨ps (mem_filter.mp pq).1,(mem_filter.mp pq).2⟩
    have count : (S.card:ℝ) ≤ ((Q.filter (· ∣ a/h)).card:ℝ) := by
      exact_mod_cast card_le_card incl
    have sig : (S.card:ℝ) ≤ C₀*x := count.trans total
    have load := (slow_actual_profile_load M U a Q z um
      (mem_Ioc.mp (src (sub at'))).1 price (Subset.refl Q)).2 sf
    have full : (Q.filter (· ∣ a/h)).sum z ≤ ((Q.filter (· ∣ a/h)).card:ℝ) := by
      calc
        _ ≤ ∑ _p ∈ Q.filter (· ∣ a/h), (1:ℝ) := sum_le_sum fun p pq =>
          zu p (mem_filter.mp (mem_filter.mp pq).1).1
        _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one]
    refine ⟨unsat,by simpa only [mul_assoc] using rank,Nat.le_floor sig,over,Or.inr ?_,?_⟩
    · intro p pq
      exact (mem_filter.mp (mem_filter.mp pq).1).2.le
    · change Z a = slowActualLoad U z h+(Q.filter (· ∣ a/h)).sum z at load
      linarith only [load,full,total,unsat]
  have bound := prune x θ (1+C₀*x) s M U R P T z xp logx
    (by dsimp [θ]; positivity) (by positivity) mass hu um ul ps zn price (sub.trans src) retained
  have coeff : (δ/4/(1+δ/4))*(x^12/K)*θ = q*x^10 := by
    dsimp [θ,q]
    field_simp [xp.ne',kp.ne',(by positivity : (0:ℝ) < 1+δ/4).ne'] <;> ring
  rw [coeff] at bound
  have rankBound : (R:ℝ) ≤ (Real.exp (Real.log x))^3 := by
    rw [Real.exp_log xp]
    calc
      (R:ℝ) ≤ C₀*x := Nat.floor_le (by positivity)
      _ ≤ x*x := mul_le_mul_of_nonneg_right xc xp.le
      _ = x^2 := by ring
      _ ≤ x^3 := pow_le_pow_right₀ x1 (by decide : 2 ≤ 3)
  have strips := slow_actual_dyadic_strip_bound (Real.log x) R logx rankBound
  have oneX : 1+C₀*x ≤ (C₀+1)*x := by nlinarith only [x1]
  have comparison : (1+C₀*x)*penalty*((Nat.log 2 R:ℝ)+1) ≤ H*n*x^3 := by
    calc
      _ ≤ ((C₀+1)*x)*(K₀*n*x)*((3/Real.log 2+1)*Real.log x) :=
        mul_le_mul (mul_le_mul oneX budget pn (by positivity)) strips
          (by positivity) (by positivity)
      _ = H*n*x^2*Real.log x := by dsimp [H]; ring
      _ ≤ H*n*x^2*x := mul_le_mul_of_nonneg_left logxx (by positivity)
      _ = _ := by ring
  have small' : H ≤ q*ε*x := by
    have h := (div_le_iff₀ (mul_pos qp ep)).mp small
    linarith only [h]
  have gain : H*n*x^3 ≤ (q*x^10)*(ε*n) := by
    calc
      _ ≤ (q*ε*x)*n*x^3 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right small' nn) (by positivity)
      _ = q*ε*n*x^4 := by ring
      _ ≤ q*ε*n*x^10 := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ x1 (by decide : 4 ≤ 10)) (by positivity)
      _ = _ := by ring
  exact (mul_le_mul_left (mul_pos qp (pow_pos xp 10))).mp
    (bound.trans (comparison.trans gain))

/-- §5 (8): the first pruning and saturation yield the actual improved
penalty budget once the preceding full-price source exceptions are small. -/
theorem slow_eventual_actual_unsaturated_budget :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (s M : ℕ) (A D : Finset ℕ) (z : ℕ → ℝ),
      1 < M → A ⊆ window 0 M → 2*A.card ≤ M → A.Nonempty → D ⊆ A →
      Real.exp x-1 = Real.log ((M:ℝ)/A.card) →
      Real.exp x-1 ≤ 2*Real.log (Real.log (M:ℝ)) →
      (∀ p, 0 ≤ z p) → (∀ p ∈ primesTo M, z p ≤ 1) →
      0 ≤ objective A (window s M) (slowActualLoad M z) →
      let U := ⌊Real.exp (Real.log (M:ℝ)/(Real.exp x)^3)⌋₊
      let Q := (primesTo M).filter (fun p => U < p)
      reciprocalMass Q ≤ 5*x →
      (∀ a ∈ D, (∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a) ∧
        Real.exp (200*x*Real.log (U:ℝ))^2 ≤ (M:ℝ)/slowActualProfile U a) →
      (∑ a ∈ A\D, slowActualLoad M z a) ≤ A.card →
      (∑ b ∈ (window s M).filter
        (fun b => slowActualLoad U z (slowActualProfile U b) < 1),
          max (slowActualLoad M z b-1) 0) ≤ K*(A.card:ℝ)*x := by
  classical
  obtain ⟨C,cp,prune⟩ := slow_eventual_actual_total_rank_price 1 1
    zero_lt_one le_rfl zero_lt_one
  let J := 20*Real.exp (9/10)*(Real.exp 1*8+1)
  have jp : 0 < J := by dsimp [J]; positivity
  refine ⟨C+8,by positivity,?_⟩
  filter_upwards [prune,slow_eventual_actual_source_cutoff,
    eventually_ge_atTop (21:ℝ),eventually_ge_atTop J] with x pruning scales x21 xJ
  intro s M A D z mp src half ne sub deficit range zn zu good U Q mass data loss
  obtain ⟨um,hu,ul⟩ := scales M mp range
  let B := Real.exp x
  let Z := slowActualLoad M z
  let core := slowActualLoad U z
  let profile := slowActualProfile U
  let T := D.filter (fun a => core (profile a) < 1)
  let H := T.filter (fun a => 3 < Z a ∧ C*x < ((Q.filter (· ∣ a/profile a)).card:ℝ))
  let n := (A.card:ℝ)
  have xp : 0 < x := by linarith only [x21]
  have x1 : 1 ≤ x := by linarith only [x21]
  have Bp : 0 < B := Real.exp_pos _
  have B1 : 1 ≤ B := Real.one_le_exp xp.le
  have nn : 0 ≤ n := Nat.cast_nonneg _
  have price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1 := fun p pm => ⟨zn p,zu p pm⟩
  have subH : H ⊆ A := ((filter_subset _ _).trans (filter_subset _ _)).trans sub
  have bad : (∑ a ∈ H, Z a) ≤ n := by
    have p := pruning s M A H z mp src half ne subH deficit range zn zu good mass
    apply (by simpa only [one_mul] using p : _)
    intro a ah
    obtain ⟨at',over,rank⟩ := mem_filter.mp ah
    have ad := (mem_filter.mp at').1
    exact ⟨(mem_filter.mp at').2,(data a ad).1,
      by change 2+1 < Z a; linarith only [over],rank.le⟩
  have bound := slow_actual_unsaturated_penalty_budget s M U A D x (C*x) z
    src sub half ne hu um ul x21 (by positivity) price
    (fun a ad => (data a ad).1) (fun a ad => (data a ad).2) good
  have Bbig : J ≤ B := xJ.trans (by linarith only [Real.add_one_le_exp x])
  have entropy : Real.exp 1*8+B-1 ≤ (Real.exp 1*8+1)*B := by
    nlinarith only [B1,Real.exp_pos (1:ℝ)]
  have decay : Real.exp (-90*x) ≤ 1/B^2 := by
    have exponent : -90*x ≤ -(2*x) := by linarith only [xp]
    have h := Real.exp_le_exp.mpr exponent
    have eq : Real.exp (2*x) = B^2 := by
      rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.exp_nat_mul]
    rw [Real.exp_neg,eq] at h
    simpa only [one_div] using h
  have sieve : 4*(5*Real.exp (9/10)*Real.exp (-90*x))*(Real.exp 1*8+B-1) ≤ 1 := by
    calc
      _ ≤ 4*(5*Real.exp (9/10)*(1/B^2))*((Real.exp 1*8+1)*B) :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left decay (by positivity)) (by norm_num)) entropy
          (by nlinarith only [B1,Real.exp_pos (1:ℝ)]) (by positivity)
      _ = J/B := by dsimp [J]; field_simp [Bp.ne'] <;> ring
      _ ≤ 1 := (div_le_one Bp).mpr Bbig
  have satSmall : 4*(5*Real.exp (9/10)*Real.exp (-90*x))*
      ((A.card:ℝ)*(Real.exp 1*8+Real.log ((M:ℝ)/A.card))) ≤ n := by
    calc
      _ = (4*(5*Real.exp (9/10)*Real.exp (-90*x))*(Real.exp 1*8+B-1))*n := by
        rw [← deficit]
        ring
      _ ≤ 1*n := mul_le_mul_of_nonneg_right sieve nn
      _ = n := one_mul n
  change (∑ b ∈ (window s M).filter (fun b => core (profile b) < 1), max (Z b-1) 0) ≤ _ at bound ⊢
  change (∑ a ∈ A\D, Z a) ≤ n at loss
  have main : (5+C*x)*n+3*n ≤ (C+8)*n*x := by
    have h := mul_le_mul_of_nonneg_right x1 nn
    nlinarith only [h]
  exact bound.trans (by linarith only [satSmall,loss,bad,main])

end
end Erdos708
