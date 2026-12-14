import Erdos708.LowMomentCompletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Erdos708
open Finset

private theorem occupancy_prod_bounds {ι : Type*} (S : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ S, 0≤p i ∧ p i≤1) :
    let l := ∑ i∈S,p i
    let q := ∏ i∈S,(1-p i)
    0≤q ∧ q≤1 ∧ 0≤l-1+q ∧ (1+l)*q≤1 ∧
      l^2-(∑ i∈S,(p i)^2)≤2*(1+l)*(l-1+q) := by
  classical
  induction S using Finset.induction_on with
  | empty => norm_num
  | @insert i S fresh ih =>
    have ip := hp i (mem_insert_self ..)
    have hp' : ∀ j∈S,0≤p j ∧ p j≤1 :=
      fun j hj=>hp j (mem_insert_of_mem hj)
    obtain ⟨qn,q1,loss,prod,pair⟩ := ih hp'
    dsimp only at qn q1 loss prod pair ⊢
    rw [sum_insert fresh,prod_insert fresh,sum_insert fresh]
    let a := p i
    let l := ∑ j∈S,p j
    let q := ∏ j∈S,(1-p j)
    let z := ∑ j∈S,(p j)^2
    change 0≤(1-a)*q ∧ (1-a)*q≤1 ∧ 0≤a+l-1+(1-a)*q ∧
      (1+(a+l))*((1-a)*q)≤1 ∧
      (a+l)^2-(a^2+z)≤2*(1+(a+l))*(a+l-1+(1-a)*q)
    have an : 0≤a := ip.1
    have a1 : a≤1 := ip.2
    have ln : 0≤l := sum_nonneg (fun j hj=>(hp' j hj).1)
    have miss : l≤(1+l)*(1-q) := by
      change (1+l)*q≤1 at prod
      nlinarith only [prod]
    have eq : a+l-1+(1-a)*q = (l-1+q)+a*(1-q) := by ring
    have qp : 0≤1-q := sub_nonneg.mpr q1
    refine ⟨mul_nonneg (sub_nonneg.mpr a1) qn,?_,?_,?_,?_⟩
    · exact (mul_le_of_le_one_left qn (by linarith)).trans q1
    · rw [eq]
      exact add_nonneg loss (mul_nonneg an qp)
    · calc
        _ = (1+l-a*(l+a))*q := by ring
        _ ≤ (1+l)*q :=
          mul_le_mul_of_nonneg_right (sub_le_self _ (mul_nonneg an (add_nonneg ln an))) qn
        _ ≤ 1 := prod
    · rw [eq]
      change l^2-z≤2*(1+l)*(l-1+q) at pair
      change 0≤l-1+q at loss
      have m := mul_le_mul_of_nonneg_left miss (show 0≤2*a by positivity)
      have m1 := mul_nonneg an loss
      have m2 := mul_nonneg (sq_nonneg a) qp
      nlinarith only [pair,m,m1,m2]

/-- Section 3 of the group-deficit report: for independent list
assignments, the expected number of duplicated placements has a
uniform positive linear lower bound in a crowded bank. This finite
bound uses only the probability table and avoids any asymptotic
approximation to the exponential occupancy formula. -/
theorem independent_occupancy_loss {ι β : Type*} (S : Finset ι) (B : Finset β)
    (p : ι → β → ℝ) (η : ℝ) (en : 0≤η) (bn : B.Nonempty)
    (hp : ∀ i∈S,∀ b∈B,0≤p i b ∧ p i b≤1 ∧ p i b≤η)
    (mass : ∀ i∈S,∑ b∈B,p i b=1) :
    (S.card:ℝ) - (∑ b∈B, (1-∏ i∈S,(1-p i b))) ≥
      (S.card:ℝ)^2/(2*((B.card:ℝ)+S.card))-η*S.card/2 := by
  classical
  let N : ℝ := S.card
  let H : ℝ := B.card
  let D := H+N
  let l := fun b => ∑ i∈S,p i b
  let q := fun b => ∏ i∈S,(1-p i b)
  have hn : 0<H := by dsimp [H]; exact_mod_cast card_pos.mpr bn
  have nn : 0≤N := by dsimp [N]; positivity
  have dp : 0<D := add_pos_of_pos_of_nonneg hn nn
  have ln (b : β) (hb : b∈B) : 0≤l b :=
    sum_nonneg (fun i hi=>(hp i hi b hb).1)
  have total : ∑ b∈B,l b=N := by
    dsimp only [l,N]
    rw [sum_comm]
    calc
      _ = ∑ i∈S,(1:ℝ) := sum_congr rfl mass
      _ = _ := by simp
  have each (b : β) (hb : b∈B) :
      (l b)^2/(1+l b) ≤ 2*(l b-1+q b)+η*l b := by
    have z := occupancy_prod_bounds S (fun i=>p i b)
      (fun i hi=>⟨(hp i hi b hb).1,(hp i hi b hb).2.1⟩)
    dsimp only at z
    have pair : (l b)^2-(∑ i∈S,(p i b)^2)≤2*(1+l b)*(l b-1+q b) := z.2.2.2.2
    have sqsum : (∑ i∈S,(p i b)^2)≤η*l b := by
      dsimp only [l]
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have h := hp i hi b hb
      simpa [pow_two,mul_comm] using mul_le_mul_of_nonneg_left h.2.2 h.1
    apply (div_le_iff₀ (by linarith [ln b hb])).mpr
    have e := mul_nonneg (mul_nonneg en (ln b hb)) (ln b hb)
    nlinarith only [pair,sqsum,e]
  have tangent (b : β) (hb : b∈B) :
      (N*(2*H+N)*l b-N^2)/D^2≤(l b)^2/(1+l b) := by
    apply (div_le_div_iff₀ (by positivity : 0<D^2) (by linarith [ln b hb])).mpr
    dsimp only [D]
    nlinarith only [sq_nonneg (H*l b-N)]
  have tangSum : N^2/D≤∑ b∈B,(l b)^2/(1+l b) := by
    calc
      _ = ∑ b∈B,(N*(2*H+N)*l b-N^2)/D^2 := by
        simp only [div_eq_mul_inv,← sum_mul,sum_sub_distrib,← mul_sum,total,
          sum_const,nsmul_eq_mul]
        change N^2*D⁻¹=(N*(2*H+N)*N-H*N^2)*(D^2)⁻¹
        have de : D=H+N := rfl
        field_simp [dp.ne']
        rw [de]
        ring
      _ ≤ _ := sum_le_sum tangent
  have sumloss : (∑ b∈B,(l b-1+q b))=N-(∑ b∈B,(1-q b)) := by
    simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,total]
    ring
  have upper : (∑ b∈B,(l b)^2/(1+l b))≤
      2*(N-∑ b∈B,(1-q b))+η*N := by
    have h := sum_le_sum each
    rw [sum_add_distrib,← mul_sum,← mul_sum,sumloss,total] at h
    exact h
  have h := tangSum.trans upper
  have iden : N^2/(2*D)=(N^2/D)/2 := by ring
  change N-(∑ b∈B,(1-q b))≥N^2/(2*D)-η*N/2
  rw [iden]
  linarith only [h]

end Erdos708
