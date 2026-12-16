import Erdos708.SlowActualReserve
import Erdos708.SlowRareSeparation

namespace Erdos708
open Finset Filter
noncomputable section

/-!
Source: `reports/03-transfer/erdos708-slow-density-and-fixed-gap.md`, §7.
The exceptional set is the union of the two actual rare-omission source
classes.  Its full capped price is paid by the actual unsaturated penalty
and the reciprocal rare mass from §4.  It is a source deletion, not an
additional target payment.  The rank and reserve inputs are those of §§5–6.
-/

set_option maxHeartbeats 3000000 in
/-- §7: both rare-omission classes have negligible full capped price, at
fixed margin, uniformly over the source, prices and target shift. -/
theorem slow_eventual_actual_rare_full_price_exclusion
    (C₀ K σ ε : ℝ) (c1 : 1 ≤ C₀) (kp : 0 < K)
    (sp : 0 < σ) (ep : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ (s M R : ℕ) (A T E : Finset ℕ) (z : ℕ → ℝ),
      let L := Real.log (M:ℝ)
      let U := ⌊Real.exp (L/(Real.exp x)^3)⌋₊
      let profile := slowActualProfile U
      let core := slowActualLoad U z
      let Q := (primesTo M).filter (fun p => U < p)
      let P := Q.filter (fun p => 1/x^2 < z p)
      let κ := 1/x^2
      let k := ⌈2*x^2⌉₊
      let P₀ := Real.exp (L*κ/4)
      let η := 2*Real.exp (-(Real.exp x-1)/(4*(k:ℝ)))+
        (⌊1/κ^2⌋₊+1 : ℕ)*(1/Real.exp x+1/P₀)
      1 < M → U ≤ M → 2 ≤ U → 20 ≤ Real.log (U:ℝ) →
      Real.exp x-1 ≤ 2*Real.log L →
      (R:ℝ) ≤ C₀*Real.log x → reciprocalMass P ≤ C₀*Real.log x →
      E ⊆ P → reciprocalMass E ≤ η →
      (∀ q, 0 ≤ z q) → (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) →
      T ⊆ A → A ⊆ window 0 M →
      (∀ a ∈ T, let W := Q.filter (· ∣ a/profile a)
        let S := P.filter (· ∣ a/profile a)
        core (profile a) < 1 ∧
        (∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a) ∧
        (W.card:ℝ) ≤ C₀*x ∧ S.card ≤ R ∧
        U^4200 ≤ (W \ S).prod id ∧ (W \ S).prod id*S.prod id = a/profile a) →
      (∑ b ∈ (window s M).filter (fun b => core (profile b) < 1),
        max (slowActualLoad M z b-1) 0) ≤ K*(A.card:ℝ)*x →
      let X := T.filter (fun a => let S := P.filter (· ∣ a/profile a)
        (2+2*σ < core (profile a)+S.sum z ∧
          ∃ p ∈ S, p ∈ E ∧ ∃ q ∈ S, q ∈ E ∧ p ≠ q) ∨
        ∃ D ⊆ S \ E, ∃ p ∈ D, ∃ e ∈ E, e ∈ S \ D ∧
          1+σ < core (profile a)+D.sum z ∧
          (D.prod id)^2 ≤ (M/profile a/U^4200)*p)
      (∑ a ∈ X, slowActualLoad M z a) ≤ ε*(A.card:ℝ) := by
  classical
  obtain ⟨C,cp,count⟩ := slow_actual_rare_source_count
  let H := (C₀+1)*((1+σ)/σ)*K
  have cn : 0 ≤ C₀ := by linarith only [c1]
  have hp : 0 < H := by dsimp [H]; positivity
  have small := slow_eventual_rare_boundary_error C₀ C 0 (ε/H) 4
    cn cp.le le_rfl (div_pos ep hp)
  filter_upwards [small,eventually_ge_atTop (21:ℝ)] with x error x21
  intro s M R A T E z L U profile core Q P κ k P₀ η
    mp um hu ul range Rb mass es rare zn price sub src retained budget X
  have xp : 0 < x := by linarith only [x21]
  have x1 : 1 ≤ x := by linarith only [x21]
  have lp : 0 < L := Real.log_pos (by exact_mod_cast mp)
  have ηp : 0 < η := by dsimp [η]; positivity
  have ps : P ⊆ Q := filter_subset _ _
  have pr (p : ℕ) (pp : p ∈ P) : p.Prime ∧ U < p :=
    ⟨(mem_filter.mp (mem_filter.mp (ps pp)).1).2,(mem_filter.mp (ps pp)).2⟩
  have coreN (h : ℕ) : 0 ≤ core h := by
    change 0 ≤ ∑ q ∈ primesTo U, min (z q*(h.factorization q:ℝ)) 1
    apply sum_nonneg
    intro q _
    exact le_min (mul_nonneg (zn q) (Nat.cast_nonneg _)) zero_le_one
  have pos (a : ℕ) (ha : a ∈ T) : 0 < a := (mem_Ioc.mp (src (sub ha))).1
  have xs : X ⊆ T := filter_subset _ _
  have bad (a : ℕ) (ha : a ∈ X) :
      let S := P.filter (· ∣ a/profile a)
      core (profile a) < 1 ∧ S.card ≤ R ∧
      S.prod id ≤ M/profile a/U^4200 ∧
      ((2+2*σ < core (profile a)+S.sum z ∧
        ∃ p ∈ S, p ∈ E ∧ ∃ q ∈ S, q ∈ E ∧ p ≠ q) ∨
       ∃ D ⊆ S, ∃ p ∈ D, ∃ e ∈ E, e ∈ S \ D ∧
         1+σ < core (profile a)+D.sum z ∧
         (D.prod id)^2 ≤ (M/profile a/U^4200)*p) := by
    intro S
    have ht := xs ha
    obtain ⟨su,sf,total,sig,reserve,fac⟩ := retained a ht
    refine ⟨su,sig,?_,?_⟩
    · apply (Nat.le_div_iff_mul_le (pow_pos (show 0 < U by omega) 4200)).mpr
      calc
        S.prod id*U^4200 ≤ S.prod id*
            ((Q.filter (· ∣ a/profile a) \ S).prod id) := Nat.mul_le_mul_left _ reserve
        _ = a/profile a := by rw [mul_comm]; exact fac
        _ ≤ M/profile a := Nat.div_le_div_right
          (by simpa only [zero_add] using (mem_Ioc.mp (src (sub ht))).2)
    · rcases (mem_filter.mp ha).2 with two|⟨D,ds,p,pd,e,ee,es,sat,geo⟩
      · exact Or.inl two
      · exact Or.inr ⟨D,ds.trans sdiff_subset,p,pd,e,ee,es,sat,geo⟩
  have paid := count s M U R η σ κ P E X z core profile hu ul ηp rare sp
    (by dsimp [κ]; positivity) pr (fun q hq => pr q (es hq)) zn
    (fun q hq => (mem_filter.mp hq).2.le) coreN
    (fun a ap => slowActualProfile_spec U a ap) (xs.trans (sub.trans src)) bad
  have target (b : ℕ) (hb : b ∈ window s M) :
      core (profile b)+(P.filter (· ∣ b)).sum z ≤ slowActualLoad M z b :=
    (slow_actual_profile_load M U b P z um
      ((Nat.zero_le s).trans_lt (mem_Ioc.mp hb).1) price ps).1
  let J := C*((2:ℝ)^R*Real.exp (reciprocalMass P))*η
  let α := (σ/(1+σ))*(1/J)*κ
  let β := ((1+σ)/σ)*J*x^2
  have jp : 0 < J := by dsimp [J]; positivity
  have betaN : 0 ≤ β := by dsimp [β]; positivity
  have payment : α*(X.card:ℝ) ≤ K*(A.card:ℝ)*x := by
    apply paid.trans
    apply le_trans _ budget
    apply sum_le_sum
    intro b hb
    exact max_le_max (sub_le_sub_right (target b (mem_filter.mp hb).1) 1) le_rfl
  have inverse : β*α=1 := by
    dsimp [β,α,κ]
    field_simp [sp.ne',xp.ne',jp.ne',show 1+σ ≠ 0 by positivity]
    <;> ring
  have card : (X.card:ℝ) ≤ β*(K*(A.card:ℝ)*x) := by
    calc
      (X.card:ℝ) = β*(α*(X.card:ℝ)) := by rw [← mul_assoc,inverse,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left payment betaN
  have cap (a : ℕ) (ha : a ∈ X) : slowActualLoad M z a ≤ (C₀+1)*x := by
    have ht := xs ha
    obtain ⟨su,sf,total,sig,reserve,fac⟩ := retained a ht
    have val := (slow_actual_profile_load M U a P z um (pos a ht) price ps).2 sf
    have sumCap : (Q.filter (· ∣ a/profile a)).sum z ≤
        ((Q.filter (· ∣ a/profile a)).card:ℝ) := by
      calc
        _ ≤ ∑ _q ∈ Q.filter (· ∣ a/profile a), (1:ℝ) :=
          sum_le_sum fun q hq => (price q (mem_filter.mp (mem_filter.mp hq).1).1).2
        _ = _ := by simp
    linarith only [val,sumCap,total,su,x1]
  have err : x^4*J ≤ ε/H := by
    have h := error L (reciprocalMass P) R lp range Rb mass
    convert h.1 using 1 <;> dsimp [J,η,κ,k,P₀] <;> ring
  calc
    (∑ a ∈ X, slowActualLoad M z a) ≤ ∑ _a ∈ X, (C₀+1)*x := sum_le_sum cap
    _ = ((C₀+1)*x)*(X.card:ℝ) := by simp [mul_comm]
    _ ≤ ((C₀+1)*x)*(β*(K*(A.card:ℝ)*x)) :=
      mul_le_mul_of_nonneg_left card (by positivity)
    _ = (H*(A.card:ℝ))*(x^4*J) := by dsimp [H,β]; ring
    _ ≤ (H*(A.card:ℝ))*(ε/H) := mul_le_mul_of_nonneg_left err (by positivity)
    _ = ε*(A.card:ℝ) := by field_simp [hp.ne'] <;> ring

end
end Erdos708
