import Erdos708.ArithmeticMoments
import Erdos708.RemainingFiniteTransfer

namespace Erdos708
open Finset
noncomputable section

theorem joint_independent_laplace_product (P : Finset ℕ) (r w : ℕ → ℝ) (s : ℝ) :
    (∑ B ∈ P.powerset, (∏ p ∈ B, r p)*(∏ p ∈ P \ B, (1-r p))*
      Real.exp (-s*∑ p ∈ B, w p)) =
      ∏ p ∈ P, (r p*Real.exp (-s*w p)+(1-r p)) := by
  classical
  rw [prod_add]
  apply sum_congr rfl
  intro B _
  rw [mul_sum, Real.exp_sum, prod_mul_distrib]
  ring

theorem joint_independent_exponential_moment (P : Finset ℕ) (r w : ℕ → ℝ)
    (rp : ∀ p ∈ P, 0 ≤ r p ∧ r p ≤ 1)
    (wp : ∀ p ∈ P, w p ≤ 1) :
    (∑ B ∈ P.powerset, (∏ p ∈ B, r p)*(∏ p ∈ P \ B, (1-r p))*
      Real.exp (∑ p ∈ B, w p)) ≤ Real.exp ((Real.exp 1-1)*∑ p ∈ P, r p) := by
  classical
  have eq := joint_independent_laplace_product P r w (-1)
  simp only [neg_neg, one_mul] at eq
  rw [eq, mul_sum, Real.exp_sum]
  apply prod_le_prod
  · intro p hp
    exact add_nonneg (mul_nonneg (rp p hp).1 (Real.exp_pos _).le) (sub_nonneg.mpr (rp p hp).2)
  · intro p hp
    have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (wp p hp)) (rp p hp).1
    have h' : r p*Real.exp (w p)+(1-r p) ≤ (Real.exp 1-1)*r p+1 := by linarith
    exact h'.trans (Real.add_one_le_exp _)

theorem joint_hinge_exponential_tail (S : Finset ℕ) (m X : ℕ → ℝ) (d K C : ℝ)
    (mp : ∀ b ∈ S, 0 ≤ m b) (xp : ∀ b ∈ S, 0 ≤ X b)
    (dp : 0 ≤ d) (mom : (∑ b ∈ S, m b*Real.exp (X b)) ≤ C) :
    (∑ b ∈ S.filter (fun b => K ≤ X b), m b*max (X b-d) 0) ≤
      (2*Real.exp (-K/2))*C := by
  classical
  have point (b : ℕ) (hb : b ∈ S.filter (fun b => K ≤ X b)) :
      m b*max (X b-d) 0 ≤ (2*Real.exp (-K/2))*(m b*Real.exp (X b)) := by
    have bs := (mem_filter.mp hb).1
    have hx := (mem_filter.mp hb).2
    have a : max (X b-d) 0 ≤ X b := max_le (by linarith) (xp b bs)
    have ex : X b ≤ 2*Real.exp (X b/2) := by
      linarith [Real.add_one_le_exp (X b/2)]
    have e : Real.exp (X b/2) ≤ Real.exp (-K/2)*Real.exp (X b) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have all := a.trans (ex.trans (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 2)))
    have paid := mul_le_mul_of_nonneg_left all (mp b bs)
    convert paid using 1 <;> ring
  have sub : (∑ b ∈ S.filter (fun b => K ≤ X b), m b*Real.exp (X b)) ≤
      ∑ b ∈ S, m b*Real.exp (X b) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun b hb _ => mul_nonneg (mp b hb) (Real.exp_pos _).le)
  calc
    _ ≤ ∑ b ∈ S.filter (fun b => K ≤ X b), (2*Real.exp (-K/2))*(m b*Real.exp (X b)) := sum_le_sum point
    _ = (2*Real.exp (-K/2))*(∑ b ∈ S.filter (fun b => K ≤ X b), m b*Real.exp (X b)) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub.trans mom) (by positivity)

theorem slow_short_pair_coprime (p u v U N : ℕ)
    (pp : 0 < p) (uv : p*u*v ≤ N)
    (rough : u.gcd v ≠ 1 → U ≤ u.gcd v)
    (short : N < U*(p*u).lcm (p*v)) : u.gcd v = 1 := by
  by_contra h
  have a : (p*u).lcm (p*v) ∣ p*(u.lcm v) :=
    Nat.lcm_dvd (Nat.mul_dvd_mul_left p (Nat.dvd_lcm_left u v))
      (Nat.mul_dvd_mul_left p (Nat.dvd_lcm_right u v))
  have up : u ≠ 0 := by
    intro e
    simp [e] at short
  have vp : v ≠ 0 := by
    intro e
    simp [e] at short
  have b : (p*u).lcm (p*v) ≤ p*(u.lcm v) :=
    Nat.le_of_dvd (Nat.mul_pos pp (Nat.pos_of_ne_zero (Nat.lcm_ne_zero up vp))) a
  have c : U*(p*u).lcm (p*v) ≤ u.gcd v*(p*(u.lcm v)) :=
    Nat.mul_le_mul (rough h) b
  have eq : u.gcd v*(p*(u.lcm v)) = p*u*v := by
    calc
      _ = p*(u.gcd v*u.lcm v) := by ring
      _ = _ := by rw [Nat.gcd_mul_lcm]; ring
  exact (not_lt_of_ge (c.trans (eq.le.trans uv))) short

theorem slow_relative_forbidden_bank (R Q : Finset ℕ) (H V C e : ℝ)
    (lower : (1-e)*H*V ≤ (R.card:ℝ))
    (each : ∀ q ∈ Q, ((R.filter (q ∣ ·)).card:ℝ) ≤ C*H*V/(q:ℝ)) :
    (1-e-C*(∑ q ∈ Q, 1/(q:ℝ)))*H*V ≤
      ((R.filter (fun b => ∀ q ∈ Q, ¬ q ∣ b)).card:ℝ) := by
  classical
  let B := R.filter (fun b => ∃ q ∈ Q, q ∣ b)
  have split : (R.filter (fun b => ∀ q ∈ Q, ¬ q ∣ b)).card+B.card = R.card := by
    have h := filter_card_add_filter_neg_card_eq_card (s := R) (p := fun b => ∃ q ∈ Q, q ∣ b)
    simpa [B,not_exists,not_and,add_comm] using h
  have eq : B = Q.biUnion (fun q => R.filter (q ∣ ·)) := by
    ext b
    simp only [B,mem_filter,mem_biUnion]
    tauto
  have count := card_biUnion_le (s := Q) (t := fun q => R.filter (q ∣ ·))
  rw [← eq] at count
  have realcount : (B.card:ℝ) ≤ ∑ q ∈ Q, ((R.filter (q ∣ ·)).card:ℝ) := by exact_mod_cast count
  have all := realcount.trans (sum_le_sum each)
  have splitR : (((R.filter (fun b => ∀ q ∈ Q, ¬ q ∣ b)).card:ℝ))+(B.card:ℝ) = R.card := by exact_mod_cast split
  have norm : (∑ q ∈ Q, C*H*V/(q:ℝ)) = C*H*V*(∑ q ∈ Q, 1/(q:ℝ)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    ring
  rw [norm] at all
  nlinarith only [lower,all,splitR]

/-- Product Bernoulli mass on a finite mask. -/
def jointBernoulliMass (P : Finset ℕ) (r : ℕ → ℝ) (B : Finset ℕ) : ℝ :=
  (∏ p ∈ B, r p)*(∏ p ∈ P \ B, (1-r p))

/-- The product law matches every inclusion moment, including the empty
moment. The identity is algebraic and does not require bounds on r. -/
theorem joint_bernoulli_inclusion (P D : Finset ℕ) (r : ℕ → ℝ) (sub : D ⊆ P) :
    (∑ B ∈ P.powerset, if D ⊆ B then jointBernoulliMass P r B else 0) =
      ∏ p ∈ D, r p := by
  classical
  let g : ℕ → ℝ := fun p => if p ∈ D then 0 else 1-r p
  have eq : (∏ p ∈ P, (r p+g p)) = ∏ p ∈ D, r p := by
    calc
      _ = ∏ p ∈ P, if p ∈ D then r p else 1 := by
        apply prod_congr rfl
        intro p _
        by_cases h : p ∈ D <;> simp [g,h]
      _ = _ := by
        rw [← prod_filter]
        have s : P.filter (fun p => p ∈ D)=D := by
          ext p
          simp only [mem_filter]
          exact ⟨fun h => h.2,fun h => ⟨sub h,h⟩⟩
        rw [s]
  rw [← eq,prod_add]
  apply sum_congr rfl
  intro B _
  by_cases h : D ⊆ B
  · rw [if_pos h]
    unfold jointBernoulliMass
    congr 1
    apply prod_congr rfl
    intro p hp
    have nd : p ∉ D := fun pd => (mem_sdiff.mp hp).2 (h pd)
    simp [g,nd]
  · rw [if_neg h]
    have ex : ∃ p ∈ D, p ∉ B := by
      by_contra n
      apply h
      intro p hp
      by_contra pb
      exact n ⟨p,hp,pb⟩
    obtain ⟨p,pd,pb⟩ := ex
    have pm : p ∈ P \ B := mem_sdiff.mpr ⟨sub pd,pb⟩
    have zero : (∏ q ∈ P \ B, g q)=0 := by
      rw [← insert_erase pm,prod_insert (not_mem_erase _ _)]
      simp [g,pd]
    rw [zero,mul_zero]

/-- The heavy-mask mixture of §4.2: a rare product-law branch, singleton
correction masses, and the remaining mass on the empty mask. -/
def jointHeavyDualMass (P : Finset ℕ) (r : ℕ → ℝ) (s : ℝ)
    (B : Finset ℕ) : ℝ :=
  s^2*jointBernoulliMass P (fun p => r p/s) B +
    (∑ p ∈ P, if B = {p} then (1-s)*r p else 0) +
    (if B = ∅ then 1-s^2-(1-s)*(∑ p ∈ P,r p) else 0)

private theorem joint_heavy_integral (P : Finset ℕ) (r : ℕ → ℝ) (s : ℝ)
    (f : Finset ℕ → ℝ) :
    (∑ B ∈ P.powerset, jointHeavyDualMass P r s B*f B) =
      s^2*(∑ B ∈ P.powerset, jointBernoulliMass P (fun p => r p/s) B*f B) +
      (∑ p ∈ P, (1-s)*r p*f {p}) +
      (1-s^2-(1-s)*(∑ p ∈ P,r p))*f ∅ := by
  classical
  have delta (X : Finset ℕ) (hx : X ⊆ P) (c : ℝ) :
      (∑ B ∈ P.powerset, (if B=X then c else 0)*f B)=c*f X := by
    rw [sum_eq_single X]
    · simp
    · intro B _ ne
      simp [ne]
    · intro h
      exact (h (mem_powerset.mpr hx)).elim
  have single : (∑ B ∈ P.powerset,
      (∑ p ∈ P, if B={p} then (1-s)*r p else 0)*f B) =
      ∑ p ∈ P, (1-s)*r p*f {p} := by
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun p hp => delta {p} (singleton_subset_iff.mpr hp) _
  unfold jointHeavyDualMass
  simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum]
  rw [single,delta ∅ (empty_subset P)]

/-- Exact finite dual probability law used in §4.2. It matches mass,
every singleton and every distinct pair, and its heavy hinge cost is
at most s times the reciprocal mass. No asymptotic prime input is assumed. -/
theorem joint_heavy_dual_probability (P : Finset ℕ) (r : ℕ → ℝ) (s : ℝ)
    (sp : 0 < s) (su : s ≤ 1) (rp : ∀ p ∈ P, 0 ≤ r p ∧ r p ≤ s)
    (mass : (∑ p ∈ P,r p) ≤ 1) :
    let ν := jointHeavyDualMass P r s
    (∀ B ∈ P.powerset, 0 ≤ ν B) ∧
    (∑ B ∈ P.powerset, ν B)=1 ∧
    (∀ p ∈ P, (∑ B ∈ P.powerset, if p ∈ B then ν B else 0)=r p) ∧
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      (∑ B ∈ P.powerset, if p ∈ B ∧ q ∈ B then ν B else 0)=r p*r q) ∧
    (∑ B ∈ P.powerset, ν B*max ((B.card:ℝ)-1) 0) ≤ s*(∑ p ∈ P,r p) := by
  classical
  intro ν
  let ρ := jointBernoulliMass P (fun p => r p/s)
  have rnon (p : ℕ) (hp : p ∈ P) : 0 ≤ r p/s := div_nonneg (rp p hp).1 sp.le
  have rle (p : ℕ) (hp : p ∈ P) : r p/s ≤ 1 := (div_le_one sp).mpr (rp p hp).2
  have non (B : Finset ℕ) (hb : B ∈ P.powerset) : 0 ≤ ρ B := by
    unfold ρ jointBernoulliMass
    apply mul_nonneg <;> apply prod_nonneg
    · intro p hp
      exact rnon p (mem_powerset.mp hb hp)
    · intro p hp
      exact sub_nonneg.mpr (rle p (mem_sdiff.mp hp).1)
  have rest : 0 ≤ 1-s^2-(1-s)*(∑ p ∈ P,r p) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr su)
      (show 0 ≤ 1+s-(∑ p ∈ P,r p) by linarith)]
  have nn (B : Finset ℕ) (hb : B ∈ P.powerset) : 0 ≤ ν B := by
    change 0 ≤ s^2*ρ B+(∑ p ∈ P, if B={p} then (1-s)*r p else 0)+
      (if B=∅ then 1-s^2-(1-s)*(∑ p ∈ P,r p) else 0)
    apply add_nonneg
    · apply add_nonneg (mul_nonneg (sq_nonneg s) (non B hb))
      apply sum_nonneg
      intro p hp
      split
      · exact mul_nonneg (sub_nonneg.mpr su) (rp p hp).1
      · exact le_rfl
    · split
      · exact rest
      · exact le_rfl
  have moment (D : Finset ℕ) (hd : D ⊆ P) :
      (∑ B ∈ P.powerset, if D ⊆ B then ν B else 0) =
      s^2*(∏ p ∈ D,r p/s) +
      (∑ p ∈ P, if D ⊆ {p} then (1-s)*r p else 0) +
      (if D ⊆ (∅ : Finset ℕ) then 1-s^2-(1-s)*(∑ p ∈ P,r p) else 0) := by
    have e := joint_heavy_integral P r s (fun B => if D ⊆ B then (1:ℝ) else 0)
    simp only [mul_ite,mul_one,mul_zero] at e
    rw [joint_bernoulli_inclusion P D (fun p => r p/s) hd] at e
    exact e
  have total : (∑ B ∈ P.powerset, ν B)=1 := by
    have e := moment ∅ (empty_subset P)
    simp only [empty_subset,if_true,prod_empty,mul_one] at e
    rw [← mul_sum] at e
    linarith only [e]
  have one (p : ℕ) (hp : p ∈ P) :
      (∑ B ∈ P.powerset, if p ∈ B then ν B else 0)=r p := by
    have e := moment {p} (singleton_subset_iff.mpr hp)
    simp only [singleton_subset_iff,mem_singleton,prod_singleton,not_mem_empty,if_false] at e
    have v : (∑ q ∈ P, if p=q then (1-s)*r q else 0)=(1-s)*r p := by
      rw [sum_eq_single p]
      · simp
      · intro q _ ne
        simp [Ne.symm ne]
      · exact fun h => (h hp).elim
    rw [v] at e
    have h : s^2*(r p/s)+(1-s)*r p=r p := by
      field_simp [sp.ne'] <;> ring
    simpa [h] using e
  have pair (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ P) (ne : p ≠ q) :
      (∑ B ∈ P.powerset, if p ∈ B ∧ q ∈ B then ν B else 0)=r p*r q := by
    have sub : ({p,q}:Finset ℕ) ⊆ P := by
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with h|h
      · simpa [h] using hp
      · simpa [h] using hq
    have e := moment {p,q} sub
    have pn : p ∉ ({q} : Finset ℕ) := by simpa using ne
    simp only [insert_subset_iff,singleton_subset_iff,mem_singleton,not_mem_empty,
      false_and,if_false,prod_insert pn,prod_singleton,add_zero] at e
    have z : (∑ a ∈ P, if p=a ∧ q=a then (1-s)*r a else 0)=0 := by
      apply sum_eq_zero
      intro a _
      apply if_neg
      rintro ⟨a₁,a₂⟩
      exact ne (a₁.trans a₂.symm)
    rw [z,add_zero] at e
    have h : s^2*(r p/s*(r q/s))=r p*r q := by
      field_simp [sp.ne']
    simpa [h] using e
  have count (B : Finset ℕ) (hb : B ∈ P.powerset) :
      (B.card:ℝ) = ∑ p ∈ P, if p ∈ B then 1 else 0 := by
    rw [← sum_filter]
    have eq : P.filter (fun p => p ∈ B)=B := by
      ext p
      simp only [mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨mem_powerset.mp hb h,h⟩⟩
    simp [eq]
  have mean : (∑ B ∈ P.powerset, ρ B*(B.card:ℝ))=∑ p ∈ P,r p/s := by
    calc
      _ = ∑ B ∈ P.powerset, ∑ p ∈ P, if p ∈ B then ρ B else 0 := by
        apply sum_congr rfl
        intro B hb
        rw [count B hb,mul_sum]
        apply sum_congr rfl
        intro p _
        by_cases h : p ∈ B <;> simp [h]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro p hp
        simpa [ρ,singleton_subset_iff] using
          joint_bernoulli_inclusion P {p} (fun q => r q/s) (singleton_subset_iff.mpr hp)
  have upper : (∑ B ∈ P.powerset, ρ B*max ((B.card:ℝ)-1) 0) ≤
      ∑ p ∈ P,r p/s := by
    rw [← mean]
    apply sum_le_sum
    intro B hb
    exact mul_le_mul_of_nonneg_left (max_le (by linarith) (Nat.cast_nonneg _)) (non B hb)
  have paid := joint_heavy_integral P r s (fun B => max ((B.card:ℝ)-1) 0)
  simp only [card_singleton,Nat.cast_one,sub_self,max_self,mul_zero,sum_const_zero,
    card_empty,Nat.cast_zero,zero_sub,show max (-1:ℝ) 0=0 by norm_num,add_zero] at paid
  change (∑ B ∈ P.powerset, ν B*max ((B.card:ℝ)-1) 0) =
    s^2*(∑ B ∈ P.powerset, ρ B*max ((B.card:ℝ)-1) 0) at paid
  refine ⟨nn,total,one,pair,?_⟩
  rw [paid]
  calc
    _ ≤ s^2*(∑ p ∈ P,r p/s) := mul_le_mul_of_nonneg_left upper (sq_nonneg s)
    _ = s*(∑ p ∈ P,r p) := by
      rw [mul_sum,mul_sum]
      apply sum_congr rfl
      intro p _
      field_simp [sp.ne'] <;> ring

end
end Erdos708
