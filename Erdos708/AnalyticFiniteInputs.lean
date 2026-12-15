import Erdos708.DenseGap
import Erdos708.ProductRounding
import Erdos708.Placement
import Erdos708.Atoms
import Erdos708.SelbergWeights
import Erdos708.ArithmeticMoments
import Erdos708.PrimeLog
import Erdos708.CappedMoments
import Erdos708.SieveRelative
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
  simp only [mul_assoc,← mul_sum]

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
      field_simp [sp.ne'] <;> ring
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


/-- The independent product of the heavy dual law and the light
Bernoulli law matches every mixed moment having at most two heavy
labels, and gives the full hinge upper bound of §4.2. -/
theorem joint_heavy_light_dual (P Q : Finset ℕ) (r : ℕ → ℝ) (s : ℝ)
    (sp : 0<s) (su : s≤1) (rp : ∀ p∈P, 0≤r p ∧ r p≤s)
    (mass : (∑ p∈P,r p)≤1) (rq : ∀ q∈Q, 0≤r q ∧ r q≤1) :
    let ν := jointHeavyDualMass P r s
    let π := jointBernoulliMass Q r
    (∀ B∈P.powerset, ∀ C∈Q.powerset, 0≤ν B*π C) ∧
    (∑ B∈P.powerset, ∑ C∈Q.powerset, ν B*π C)=1 ∧
    (∀ D⊆P, D.card≤2 → ∀ E⊆Q,
      (∑ B∈P.powerset, ∑ C∈Q.powerset,
        if D⊆B ∧ E⊆C then ν B*π C else 0) =
        (∏ p∈D,r p)*(∏ q∈E,r q)) ∧
    (∑ B∈P.powerset, ∑ C∈Q.powerset,
      ν B*π C*max ((B.card:ℝ)+(C.card:ℝ)/4-1) 0) ≤
        s*(∑ p∈P,r p)+(∑ q∈Q,r q)/4 := by
  classical
  intro ν π
  have law := joint_heavy_dual_probability P r s sp su rp mass
  dsimp only at law
  obtain ⟨nn,nt,ns,np,nh⟩ := law
  have pn (C : Finset ℕ) (hc : C∈Q.powerset) : 0≤π C := by
    change 0 ≤ (∏ p ∈ C, r p)*(∏ p ∈ (Q \ C), (1-r p))
    apply mul_nonneg <;> apply prod_nonneg
    · intro p hp
      exact (rq p (mem_powerset.mp hc hp)).1
    · intro p hp
      exact sub_nonneg.mpr (rq p (mem_sdiff.mp hp).1).2
  have pt : (∑ C∈Q.powerset,π C)=1 := by
    simpa only [empty_subset,if_true,prod_empty] using
      joint_bernoulli_inclusion Q ∅ r (empty_subset Q)
  have moment (D : Finset ℕ) (hd : D⊆P) (hc : D.card≤2) :
      (∑ B∈P.powerset,if D⊆B then ν B else 0)=∏ p∈D,r p := by
    rcases (show D.card=0 ∨ D.card=1 ∨ D.card=2 by omega) with h|h|h
    · have e := card_eq_zero.mp h
      subst D
      simpa only [empty_subset,if_true,prod_empty] using nt
    · obtain ⟨p,e⟩ := card_eq_one.mp h
      rw [e] at hd ⊢
      simpa only [singleton_subset_iff,prod_singleton] using ns p (hd (mem_singleton_self p))
    · obtain ⟨p,q,pq,e⟩ := card_eq_two.mp h
      rw [e] at hd ⊢
      have pn' : p∉({q}:Finset ℕ) := by simpa using pq
      simpa only [insert_subset_iff,singleton_subset_iff,prod_insert pn',prod_singleton] using
        np p (hd (by simp)) q (hd (by simp)) pq
  have factor (f g : Finset ℕ → ℝ) :
      (∑ B∈P.powerset,∑ C∈Q.powerset, f B*g C)=
        (∑ B∈P.powerset,f B)*(∑ C∈Q.powerset,g C) := by
    simp only [← mul_sum,← sum_mul]
  have total : (∑ B∈P.powerset,∑ C∈Q.powerset,ν B*π C)=1 := by
    rw [factor,nt,pt,mul_one]
  have mix (D : Finset ℕ) (hd : D⊆P) (hc : D.card≤2) (E : Finset ℕ) (he : E⊆Q) :
      (∑ B∈P.powerset,∑ C∈Q.powerset,
        if D⊆B ∧ E⊆C then ν B*π C else 0)=
        (∏ p∈D,r p)*(∏ q∈E,r q) := by
    have eq (B C : Finset ℕ) : (if D⊆B ∧ E⊆C then ν B*π C else 0)=
        (if D⊆B then ν B else 0)*(if E⊆C then π C else 0) := by
      by_cases h : D⊆B <;> by_cases k : E⊆C <;> simp [h,k]
    simp_rw [eq]
    rw [factor,moment D hd hc]
    rw [show (∑ C∈Q.powerset,if E⊆C then π C else 0)=∏ q∈E,r q from
      joint_bernoulli_inclusion Q E r he]
  have cnt (C : Finset ℕ) (hc : C∈Q.powerset) :
      (C.card:ℝ)=∑ q∈Q,if q∈C then 1 else 0 := by
    rw [← sum_filter]
    have e : Q.filter (fun p=>p∈C)=C := by
      ext p
      simp only [mem_filter]
      exact ⟨fun h=>h.2,fun h=>⟨mem_powerset.mp hc h,h⟩⟩
    simp [e]
  have mean : (∑ C∈Q.powerset,π C*(C.card:ℝ))=∑ q∈Q,r q := by
    calc
      _ = ∑ C∈Q.powerset,∑ q∈Q,if q∈C then π C else 0 := by
        apply sum_congr rfl
        intro C hc
        rw [cnt C hc,mul_sum]
        apply sum_congr rfl
        intro q _
        by_cases h : q∈C <;> simp [h]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro q hq
        simpa only [singleton_subset_iff,prod_singleton] using
          joint_bernoulli_inclusion Q {q} r (singleton_subset_iff.mpr hq)
  have hinge (B C : Finset ℕ) :
      max ((B.card:ℝ)+(C.card:ℝ)/4-1) 0 ≤
        max ((B.card:ℝ)-1) 0+(C.card:ℝ)/4 := by
    apply max_le
    · linarith [le_max_left ((B.card:ℝ)-1) 0]
    · exact add_nonneg (le_max_right _ _) (by positivity)
  refine ⟨fun B hb C hc=>mul_nonneg (nn B hb) (pn C hc),total,mix,?_⟩
  calc
    _ ≤ ∑ B∈P.powerset,∑ C∈Q.powerset,
          ν B*π C*(max ((B.card:ℝ)-1) 0+(C.card:ℝ)/4) := by
      apply sum_le_sum
      intro B hb
      apply sum_le_sum
      intro C hc
      exact mul_le_mul_of_nonneg_left (hinge B C) (mul_nonneg (nn B hb) (pn C hc))
    _ = (∑ B∈P.powerset,ν B*max ((B.card:ℝ)-1) 0)+
          (∑ q∈Q,r q)/4 := by
      have e (B C : Finset ℕ) :
          ν B*π C*(max ((B.card:ℝ)-1) 0+(C.card:ℝ)/4) =
          (ν B*max ((B.card:ℝ)-1) 0)*π C+ν B*(π C*(C.card:ℝ)/4) := by ring
      simp_rw [e]
      simp only [sum_add_distrib]
      rw [factor,factor,nt,pt,mul_one,one_mul]
      simp only [div_eq_mul_inv,← sum_mul,mean]
    _ ≤ _ := add_le_add_right nh _

/-- §3 (4) for one saturated profile. The source bound includes
the one possible prime above N/H*. The comparison uses full target counts. -/
theorem slow_saturated_profile (A I P : Finset ℕ) (Z z : ℕ → ℝ) (s e : ℝ)
    (sat : 1 ≤ s) (ep : 0 ≤ e) (zp : ∀ p ∈ P, 0 ≤ z p)
    (src : ∀ a ∈ A, Z a ≤ s + (∑ p ∈ P, if p ∣ a then z p else 0) + 1)
    (tgt : ∀ b ∈ I, s + (∑ p ∈ P, if p ∣ b then z p else 0) ≤ Z b)
    (size : (A.card:ℝ) ≤ (1+e)*I.card)
    (counts : ∀ p ∈ P, ((A.filter (p ∣ ·)).card:ℝ) ≤
      (1+e)*((I.filter (p ∣ ·)).card:ℝ)) :
    (∑ a ∈ A, Z a) - (∑ b ∈ I, max (Z b-1) 0) ≤
      2*(A.card:ℝ) + e*(∑ b ∈ I, max (Z b-1) 0) := by
  let F := fun a : ℕ => s-1 + (∑ p ∈ P, if p ∣ a then z p else 0)
  have expand (S : Finset ℕ) : S.sum F = (S.card:ℝ)*(s-1) +
      ∑ p ∈ P, ((S.filter (p ∣ ·)).card:ℝ)*z p := by
    unfold F
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm]
    congr 1
    apply sum_congr rfl
    intro p _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  have pay : A.sum F ≤ (1+e)*I.sum F := by
    rw [expand, expand, mul_add, mul_sum]
    apply add_le_add
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right size (sub_nonneg.mpr sat)
    · apply sum_le_sum
      intro p hp
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (counts p hp) (zp p hp)
  have lower : I.sum F ≤ ∑ b ∈ I, max (Z b-1) 0 := by
    apply sum_le_sum
    intro b hb
    apply le_max_of_le_left
    linarith [tgt b hb]
  have upper : (∑ a ∈ A, Z a) ≤ ∑ a ∈ A, (F a + 2) := by
    apply sum_le_sum
    intro a ha
    unfold F
    linarith [src a ha]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at upper
  linarith only [upper, pay, mul_le_mul_of_nonneg_left lower (show 0 ≤ 1+e by positivity)]

/-- §6, sum short intersections over the larger anchor.
H u v denotes the quotient length, A u = C N/d and K is the
reciprocal-prime estimate's coefficient. -/
theorem slow_ordered_short_intersections (U : Finset ℕ) (V : ℕ → Finset ℕ)
    (H I : ℕ → ℕ → ℝ) (A R : ℕ → ℝ) (K : ℝ)
    (ka : 0 ≤ K) (aa : ∀ u ∈ U, 0 ≤ A u)
    (ratio : ∀ u ∈ U, 1 ≤ R u)
    (length : ∀ u ∈ U, ∀ v ∈ V u, R u ≤ H u v)
    (sieve : ∀ u ∈ U, ∀ v ∈ V u, I u v ≤ A u * (1/(v:ℝ)) / Real.log (2*H u v))
    (recip : ∀ u ∈ U, ∑ v ∈ V u, 1/(v:ℝ) ≤ K * (1 + Real.log (R u))) :
    (∑ u ∈ U, ∑ v ∈ V u, I u v) ≤
      (∑ u ∈ U, A u) * (K * (1 + 1/Real.log 2)) := by
  rw [sum_mul]
  apply sum_le_sum
  intro u hu
  have rp : 0 < R u := lt_of_lt_of_le zero_lt_one (ratio u hu)
  have lp : 0 < Real.log (2*R u) := Real.log_pos (by linarith [ratio u hu])
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have cancel : 1 + Real.log (R u) ≤ (1 + 1/Real.log 2) * Real.log (2*R u) := by
    rw [Real.log_mul (by norm_num) rp.ne', add_mul, one_mul, div_mul_eq_mul_div]
    have h : 1 ≤ 1 * (Real.log 2 + Real.log (R u)) / Real.log 2 :=
      (le_div_iff₀ l2).mpr (by linarith [Real.log_nonneg (ratio u hu)])
    linarith
  calc
    _ ≤ ∑ v ∈ V u, A u * (1/(v:ℝ)) / Real.log (2*R u) := by
      apply sum_le_sum
      intro v hv
      apply (sieve u hu v hv).trans
      exact div_le_div_of_nonneg_left (mul_nonneg (aa u hu) (by positivity)) lp
        (Real.log_le_log (by positivity) (by linarith [length u hu v hv]))
    _ = A u * (∑ v ∈ V u, 1/(v:ℝ)) / Real.log (2*R u) := by
      simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum]
    _ ≤ _ := by
      apply (div_le_iff₀ lp).mpr
      rw [mul_assoc (A u), mul_assoc K]
      exact mul_le_mul_of_nonneg_left
        ((recip u hu).trans (mul_le_mul_of_nonneg_left cancel ka)) (aa u hu)

open Filter Topology
/-- §3, independent marked Laplace limit. The limit of the intensity
integrals and the bounded reciprocal mass are separate arithmetic inputs. -/
theorem joint_independent_laplace_limit (P : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
    (s L : ℝ) (hs : 0 ≤ s)
    (hp : ∀ n, ∀ p ∈ P n, 1 ≤ (p : ℝ))
    (hw : ∀ n, ∀ p ∈ P n, 0 ≤ w n p)
    (δ : ℕ → ℝ) (C : ℝ) (small : Tendsto δ atTop (𝓝 0))
    (dp : ∀ n, 0 ≤ δ n) (cut : ∀ n, ∀ p ∈ P n, 1/(p:ℝ) ≤ δ n)
    (total : ∀ n, ∑ p ∈ P n, 1/(p:ℝ) ≤ C)
    (intensity : Tendsto (fun n => ∑ p ∈ P n,
      (1/(p:ℝ)) * (Real.exp (-s*w n p) - 1)) atTop (𝓝 L)) :
    Tendsto (fun n => ∑ B ∈ (P n).powerset, (∏ p ∈ B, 1/(p:ℝ)) *
      (∏ p ∈ P n \ B, (1-1/(p:ℝ))) * Real.exp (-s*∑ p ∈ B, w n p))
      atTop (𝓝 (Real.exp L)) := by
  have mass : Tendsto (fun n => ∑ p ∈ P n, (1/(p:ℝ))^2) atTop (𝓝 0) := by
    have major := small.mul_const C
    rw [zero_mul] at major
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds major
      (fun n => sum_nonneg fun _ _ => sq_nonneg _) ?_
    intro n
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (total n) (dp n))
    rw [mul_sum]
    apply sum_le_sum
    intro p hp'
    rw [sq]
    exact mul_le_mul_of_nonneg_right (cut n p hp') (by positivity)
  let r := fun p : ℕ => 1/(p:ℝ)
  let x := fun n p => r p * (1 - Real.exp (-s*w n p))
  have est (n : ℕ) (S : Finset ℕ) (sub : S ⊆ P n) :
      0 ≤ (∏ p ∈ S, (1-x n p)) ∧ (∏ p ∈ S, (1-x n p)) ≤ 1 ∧
      (∏ p ∈ S, (1-x n p)) ≤ Real.exp (∑ p ∈ S, -x n p) ∧
      Real.exp (∑ p ∈ S, -x n p) ≤ (∏ p ∈ S, (1-x n p)) + ∑ p ∈ S, (r p)^2 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S h ih =>
      obtain ⟨a,b,c,d⟩ := ih (fun q hq => sub (mem_insert_of_mem hq))
      have pp := sub (mem_insert_self p S)
      have hr : 0 ≤ r p := by unfold r; positivity
      have hr' : r p ≤ 1 := (div_le_one (by linarith [hp n p pp] : (0:ℝ) < p)).mpr (hp n p pp)
      have hx : 0 ≤ x n p := mul_nonneg hr (sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (hw n p pp))))
      have xr : x n p ≤ r p := mul_le_of_le_one_right hr
        (sub_le_self _ (Real.exp_pos _).le)
      have y := sub_nonneg.mpr (xr.trans hr')
      have lo : 1-x n p ≤ Real.exp (-x n p) := by linarith [Real.add_one_le_exp (-x n p)]
      have hi : Real.exp (-x n p) ≤ 1-x n p + (r p)^2 := by
        rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
        have hh : 0 ≤ 1-x n p + (r p)^2 := add_nonneg y (sq_nonneg _)
        nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x n p)) hh,
          mul_nonneg (sub_nonneg.mpr xr) (add_nonneg hr hx), mul_nonneg hx (sq_nonneg (r p))]
      rw [prod_insert h, sum_insert h, sum_insert h, Real.exp_add]
      refine ⟨mul_nonneg y a, mul_le_one₀ (sub_le_self _ hx) a b,
        mul_le_mul lo c a (Real.exp_pos _).le, ?_⟩
      have z : 0 ≤ ∑ q ∈ S, (r q)^2 := sum_nonneg fun _ _ => sq_nonneg _
      have e := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
      nlinarith only [mul_le_mul_of_nonneg_left d (Real.exp_pos (-x n p)).le,
        mul_le_mul_of_nonneg_right hi a, mul_le_mul_of_nonneg_right e z,
        mul_le_mul_of_nonneg_left b (sq_nonneg (r p))]
  have eq (n : ℕ) : (∑ p ∈ P n, (1/(p:ℝ)) * (Real.exp (-s*w n p) - 1)) =
      ∑ p ∈ P n, -x n p := by
    apply sum_congr rfl
    intro p _
    unfold x r
    ring
  simp_rw [eq] at intensity
  have lower := intensity.rexp.sub mass
  rw [sub_zero] at lower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lower intensity.rexp
  · intro n
    change _ ≤ ∑ B ∈ (P n).powerset, (∏ p ∈ B, r p) *
      (∏ p ∈ P n \ B, (1-r p)) * Real.exp (-s*∑ p ∈ B, w n p)
    rw [joint_independent_laplace_product]
    refine (sub_le_iff_le_add.mpr (est n (P n) (Finset.Subset.refl _)).2.2.2).trans_eq ?_
    apply prod_congr rfl
    intro p _
    unfold x
    ring
  · intro n
    change (∑ B ∈ (P n).powerset, (∏ p ∈ B, r p) *
      (∏ p ∈ P n \ B, (1-r p)) * Real.exp (-s*∑ p ∈ B, w n p)) ≤ _
    rw [joint_independent_laplace_product]
    refine le_trans (le_of_eq ?_) (est n (P n) (Finset.Subset.refl _)).2.2.1
    apply prod_congr rfl
    intro p _
    unfold x
    ring


/-- §3 (3)–(4), common main term implies relative comparison of actual source and target counts. -/
theorem slow_relative_count_comparison (S T M e : ℝ)
    (ep : 0 ≤ e) (es : e ≤ 1/2) (mp : 0 ≤ M)
    (src : S ≤ (1+e)*M) (tgt : (1-e)*M ≤ T) :
    S ≤ (1+4*e)*T := by
  have a : 0 ≤ 1+4*e := by linarith
  have b := mul_le_mul_of_nonneg_left tgt a
  have c := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ep)
    (mul_nonneg (show 0 ≤ 1-2*e by linarith) mp)
  nlinarith only [src,b,c]

/-- §3 (4), global saturated profile sum with entropy error budget. -/
theorem slow_saturated_profile_sum (F : Finset ℕ) (A I P : ℕ → Finset ℕ)
    (Z z : ℕ → ℝ) (s : ℕ → ℝ) (e C n B : ℝ)
    (ep : 0 ≤ e) (sat : ∀ h ∈ F, 1 ≤ s h)
    (zp : ∀ h ∈ F, ∀ p ∈ P h, 0 ≤ z p)
    (src : ∀ h ∈ F, ∀ a ∈ A h,
      Z a ≤ s h + (∑ p ∈ P h, if p ∣ a then z p else 0) + 1)
    (tgt : ∀ h ∈ F, ∀ b ∈ I h,
      s h + (∑ p ∈ P h, if p ∣ b then z p else 0) ≤ Z b)
    (size : ∀ h ∈ F, ((A h).card:ℝ) ≤ (1+e)*(I h).card)
    (counts : ∀ h ∈ F, ∀ p ∈ P h, (((A h).filter (p ∣ ·)).card:ℝ) ≤
      (1+e)*(((I h).filter (p ∣ ·)).card:ℝ))
    (entropy : (∑ h ∈ F, ∑ b ∈ I h, max (Z b-1) 0) ≤ C*n*B) :
    (∑ h ∈ F, ∑ a ∈ A h, Z a) -
      (∑ h ∈ F, ∑ b ∈ I h, max (Z b-1) 0) ≤
      2*(∑ h ∈ F, ((A h).card:ℝ)) + e*(C*n*B) := by
  classical
  have point (h : ℕ) (hh : h ∈ F) :=
    slow_saturated_profile (A h) (I h) (P h) Z z (s h) e
      (sat h hh) ep (zp h hh) (src h hh) (tgt h hh) (size h hh) (counts h hh)
  have total := sum_le_sum (fun h hh => point h hh)
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at total
  exact total.trans (add_le_add_left (mul_le_mul_of_nonneg_left entropy ep) _)

/-- §8 (10), small rare cutoff forces the long forbidden-prime quotient. -/
theorem slow_small_rare_quotient (N e U H : ℝ)
    (ep : 0 < e) (up : 0 < U) (hp : 0 < H)
    (cut : e^3*U^2 ≤ N) (long : N/e ≤ H^2)
    (r : ℝ) (re : r ≤ e) :
    r ≤ H/U := by
  have a : (e*U)^2 ≤ N/e := by
    apply (le_div_iff₀ ep).mpr
    convert cut using 1 <;> ring
  have b : e*U ≤ H := by
    by_contra hn
    have hh := lt_of_not_ge hn
    have q := mul_pos (sub_pos.mpr hh) (show 0 < e*U+H by positivity)
    nlinarith only [a.trans long,q]
  exact (le_div_iff₀ up).mpr ((mul_le_mul_of_nonneg_right re up.le).trans b)


/-- §6, reciprocal mass of the marked largest prime in a short interval. -/
theorem slow_prime_interval_reciprocal (P : Finset ℕ) (L M : ℕ)
    (hl : 2 ≤ L) (hm : L ≤ M)
    (hp : ∀ p ∈ P, p.Prime ∧ L < p ∧ p ≤ M) :
    (∑ p ∈ P, 1/(p:ℝ)) ≤
      (10+Real.log (M:ℝ)-Real.log (L:ℝ))/Real.log (L:ℝ) := by
  classical
  have inc : primesTo L ⊆ primesTo M := by
    intro p hp'
    simp only [primesTo, mem_filter, mem_range] at hp' ⊢
    exact ⟨by omega, hp'.2⟩
  have sub : P ⊆ primesTo M \ primesTo L := by
    intro p hp'
    obtain ⟨pr,lo,hi⟩ := hp p hp'
    simp only [mem_sdiff, primesTo, mem_filter, mem_range]
    exact ⟨⟨by omega,pr⟩,fun h => by omega⟩
  have a := sum_le_sum_of_subset_of_nonneg sub
    (fun p _ _ => by positivity : ∀ p ∈ primesTo M \ primesTo L,
      p ∉ P → 0 ≤ (1:ℝ)/p)
  have b : (∑ p ∈ primesTo M \ primesTo L, 1/(p:ℝ)) +
      (∑ p ∈ primesTo L, 1/(p:ℝ)) = ∑ p ∈ primesTo M, 1/(p:ℝ) :=
    sum_sdiff inc
  have c := (abs_le.mp (prime_reciprocal_band_estimate L M hl hm)).2
  have lp : 0 < Real.log (L:ℝ) := Real.log_pos (by exact_mod_cast (show 1<L by omega))
  have mp : 0 < Real.log (M:ℝ) := Real.log_pos (by exact_mod_cast (show 1<M by omega))
  have d := Real.log_le_sub_one_of_pos (div_pos mp lp)
  rw [Real.log_div mp.ne' lp.ne'] at d
  have e : (∑ p ∈ P, 1/(p:ℝ)) ≤
      10/Real.log (L:ℝ) + (Real.log (M:ℝ)/Real.log (L:ℝ)-1) := by
    linarith only [a,b,c,d]
  calc
    _ ≤ _ := e
    _ = _ := by field_simp [lp.ne'] <;> ring

/-- §6, largest-prime marking and reciprocal summation over squarefree complementary products. -/
theorem slow_ordered_reciprocal_complements (P : Finset ℕ)
    (V : Finset (Finset ℕ)) (L M : Finset ℕ → ℕ) (K : ℝ)
    (kp : 0 ≤ K) (pr : ∀ p ∈ P, p.Prime)
    (sub : ∀ D ∈ V, D ⊆ P) (ne : ∀ D ∈ V, D.Nonempty)
    (hl : ∀ E ∈ P.powerset, 2 ≤ L E)
    (hm : ∀ E ∈ P.powerset, L E ≤ M E)
    (markBound : ∀ D ∈ V, ∀ h : D.Nonempty,
      L (D.erase (D.max' h)) < D.max' h ∧ D.max' h ≤ M (D.erase (D.max' h)))
    (bound : ∀ E ∈ P.powerset,
      (10+Real.log (M E:ℝ)-Real.log (L E:ℝ))/Real.log (L E:ℝ) ≤ K) :
    (∑ D ∈ V, 1/((D.prod id : ℕ):ℝ)) ≤
      K*Real.exp (∑ p ∈ P, 1/(p:ℝ)) := by
  classical
  let mark := fun D : Finset ℕ => if h : D.Nonempty then D.max' h else 0
  let splitD := fun D : Finset ℕ => (⟨D.erase (mark D),mark D⟩ : Σ _ : Finset ℕ, ℕ)
  let T := fun E : Finset ℕ => P.filter (fun p => L E < p ∧ p ≤ M E)
  let W := P.powerset.sigma T
  let wt := fun a : Σ _ : Finset ℕ, ℕ => (1/((a.1.prod id : ℕ):ℝ))*(1/(a.2:ℝ))
  have chosen (D : Finset ℕ) (h : D ∈ V) : mark D ∈ D := by
    simp only [mark,dif_pos (ne D h)]
    exact max'_mem D (ne D h)
  have into : V.image splitD ⊆ W := by
    intro a ha
    obtain ⟨D,hD,rfl⟩ := mem_image.mp ha
    have e := (erase_subset (mark D) D).trans (sub D hD)
    refine mem_sigma.mpr ⟨mem_powerset.mpr e,mem_filter.mpr ⟨sub D hD (chosen D hD),?_⟩⟩
    simpa only [splitD,mark,dif_pos (ne D hD)] using markBound D hD (ne D hD)
  have inj : Set.InjOn splitD (↑V : Set (Finset ℕ)) := by
    intro D hD E hE eq
    have same := congrArg (fun a : Σ _ : Finset ℕ, ℕ => insert a.2 a.1) eq
    simpa only [splitD,insert_erase (chosen D hD),insert_erase (chosen E hE)] using same
  have sumImage : (∑ D ∈ V, 1/((D.prod id : ℕ):ℝ)) = ∑ a ∈ V.image splitD, wt a := by
    rw [sum_image (fun _ hu _ hv h => inj hu hv h)]
    apply sum_congr rfl
    intro D hD
    change 1/((D.prod id : ℕ):ℝ) =
      (1/(((D.erase (mark D)).prod id : ℕ):ℝ))*(1/(mark D:ℝ))
    have eq : (D.erase (mark D)).prod id * mark D = D.prod id := by
      simpa only [id_eq] using prod_erase_mul D id (chosen D hD)
    rw [div_mul_div_comm,one_mul,← Nat.cast_mul,eq]
  rw [sumImage]
  refine (sum_le_sum_of_subset_of_nonneg into (fun a _ _ => by unfold wt; positivity)).trans ?_
  rw [sum_sigma]
  calc
    _ ≤ ∑ E ∈ P.powerset, (1/((E.prod id : ℕ):ℝ))*K := by
      apply sum_le_sum
      intro E hE
      have c := slow_prime_interval_reciprocal (T E) (L E) (M E) (hl E hE) (hm E hE)
        (fun p hp => ⟨pr p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
      change (∑ p ∈ T E, (1/((E.prod id : ℕ):ℝ))*(1/(p:ℝ))) ≤ _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (c.trans (bound E hE)) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul,mul_comm K]
      apply mul_le_mul_of_nonneg_right _ kp
      simpa only [one_pow,one_mul] using subproduct_reciprocal_weight_le P 1 zero_le_one


/-- §2–3, global hinge penalty bound directly from the capped mean and subset entropy. -/
theorem slow_entropy_penalty_budget (M J s : ℕ) (A P : Finset ℕ)
    (w : ℕ → ℕ → ℝ)
    (mp : 0 < M) (mj : M ≤ J) (primes : ∀ p ∈ P, p.Prime)
    (size : P.card ≤ M) (zero : ∀ p ∈ P, w p 0 = 0)
    (mono : ∀ p ∈ P, Monotone (w p))
    (cap : ∀ p ∈ P, ∀ j, w p j ≤ 1) (bank : A ⊆ window 0 M)
    (half : 2*A.card ≤ M) (ne : A.Nonempty)
    (good : 0 ≤ objective A (window s M) (cappedLoad P w)) :
    (∑ b ∈ window s M, max (cappedLoad P w b-1) 0) ≤
      (A.card:ℝ)*(Real.exp 1*8+Real.log ((M:ℝ)/A.card)) := by
  have ep := (capped_mean_and_entropy M J s A P w mp mj primes size
    zero mono cap bank half good).2 A bank ne
  have hp : (0:ℝ) < M := by exact_mod_cast mp
  have ha : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ne
  have eq : Real.log (Real.exp (Real.exp 1*8)*M/A.card) =
      Real.exp 1*8+Real.log ((M:ℝ)/A.card) := by
    rw [mul_div_assoc,Real.log_mul (Real.exp_pos _).ne' (div_pos hp ha).ne',Real.log_exp]
  rw [eq] at ep
  unfold objective at good
  linarith only [good,ep]

/-- §5 (7), finite rooted family comparison from the first and second bank moments. -/
theorem slow_root_family_comparison
    (F : Finset (ℕ×ℕ)) (I : Finset ℕ) (D : ℕ×ℕ → Finset ℕ)
    (C : ℕ×ℕ → ℕ → Finset ℕ) (E : ℕ×ℕ → Finset ℕ)
    (profile : ℕ → ℕ) (P : ℕ → Finset ℕ) (w Z : ℕ → ℝ)
    (S : ℕ×ℕ → ℝ) (σ θ c K b0 : ℝ)
    (sp : 0<σ) (tp : 0<θ) (cp : 0<c) (kp : 0<K) (bp : 0<b0)
    (wp : ∀ p, 0≤w p) (root : ∀ e∈F, θ≤w e.2)
    (sn : ∀ e∈F, 0≤S e)
    (inside : ∀ e∈F, (D e).biUnion (C e) ⊆ I)
    (bank : ∀ e∈F, ∀ b∈(D e).biUnion (C e),
      profile b=e.1 ∧ e.2∈P b ∧ 1+σ≤Z b)
    (load : ∀ b∈I, (P b).sum w≤Z b)
    (single : ∀ e∈F, c*S e≤∑ d∈D e, ((C e d).card:ℝ))
    (pair : ∀ e∈F, (∑ d∈D e, ∑ f∈D e, ((C e d ∩ C e f).card:ℝ))≤K*S e)
    (multiplicity : ∀ e∈F, ((E e).card:ℝ)≤b0*S e) :
    (σ/(1+σ))*(c^2/(K*b0))*θ*(∑ e∈F, ((E e).card:ℝ))≤
      ∑ b∈I, max (Z b-1) 0 := by
  classical
  let R := c^2/(K*b0)
  have rp : 0≤R := by unfold R; positivity
  have expand : ∀ e∈F, R*((E e).card:ℝ)≤((D e).biUnion (C e)).card := by
    intro e he
    by_cases h : S e=0
    · have eq : ((E e).card:ℝ)=0 := by
        have m := multiplicity e he
        rw [h,mul_zero] at m
        exact le_antisymm m (Nat.cast_nonneg _)
      rw [eq,mul_zero]
      positivity
    · have so : 0<S e := lt_of_le_of_ne (sn e he) (Ne.symm h)
      have support := adaptive_family_support_bound (D e) (C e) (S e) c K
        so cp.le kp (single e he) (pair e he)
      calc
        _ ≤ R*(b0*S e) := mul_le_mul_of_nonneg_left (multiplicity e he) rp
        _ = c^2*S e/K := by
          unfold R
          field_simp [kp.ne',bp.ne'] <;> ring
        _ ≤ _ := support
  have paid := anchor_rooted_family_payment F I (fun e => (D e).biUnion (C e)) E
    profile P w Z σ R sp rp wp inside bank load expand
  have weighted : θ*(∑ e∈F, ((E e).card:ℝ))≤
      ∑ e∈F, w e.2*((E e).card:ℝ) := by
    rw [mul_sum]
    exact sum_le_sum fun e he => mul_le_mul_of_nonneg_right (root e he) (Nat.cast_nonneg _)
  have scale : 0≤σ/(1+σ)*R := mul_nonneg (div_nonneg sp.le (by linarith)) rp
  calc
    _ = (σ/(1+σ)*R)*(θ*(∑ e∈F, ((E e).card:ℝ))) := by unfold R; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left weighted scale).trans paid


/-- §3 (3), finite assembly of the slow-scale relative sieve error from the band and floor budgets. -/
theorem slow_sieve_block_relative_error
    (S Q P : ℕ → Finset ℕ) (k : ℕ → ℕ) (H E δ : ℕ → ℝ)
    (m d : ℕ) (ell : ℝ) (el : 0≤ell)
    (hp : ∀ i,0≤H i) (ep : ∀ i,0≤E i) (dn : ∀ i,0≤δ i)
    (pr : ∀ i,∀ p∈P i,p.Prime)
    (sep : ∀ i,∀ p∈P i,∀ q∈Q i,Nat.Coprime p q)
    (ss : ∀ i,S (i+1)=siftRows (S i) (P i))
    (qs : ∀ i,Q (i+1)=Q i ∪ P i)
    (hs : ∀ i,H (i+1)=H i*sieveProd (P i) (-1))
    (es : ∀ i,E (i+1)=E i*(((P i).card:ℝ)+1)^k i)
    (ds : ∀ i,δ (i+1)=δ i*Real.exp (3*reciprocalMass (P i))+
      Real.exp (10*reciprocalMass (P i))/(8:ℝ)^k i)
    (base : ∀ d : ℕ,0<d → (∀ q∈Q 0,Nat.Coprime d q) →
      |(countLevel (S 0) d:ℝ)-H 0/d|≤E 0+H 0*δ 0/d)
    (dz : δ 0=0) (mass : ∀ i<m, reciprocalMass (P i)≤10)
    (depth : ∀ i<m,64*ell+24*((m-(i+1):ℕ):ℝ)+100≤k i)
    (dp : 0<d) (free : ∀ q∈Q m,Nat.Coprime d q)
    (rounding : E m≤Real.exp (-90*ell)*(H m/d)) :
    |(countLevel (S m) d:ℝ)-H m/d|≤
      2*Real.exp (-90*ell)*(H m/d) := by
  have delta : ∀ i≤m, δ i≤Real.exp (-90*ell-32*((m-i:ℕ):ℝ)) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [dz]
      positivity
    | succ i ih =>
      intro hi
      have im : i<m := by omega
      have eq : m-i=(m-(i+1))+1 := by omega
      have prev := ih (by omega)
      rw [eq,Nat.cast_add,Nat.cast_one] at prev
      rw [ds i]
      exact slow_sieve_relative_contraction ell ((m-(i+1):ℕ):ℝ)
        (reciprocalMass (P i)) (δ i) (k i) el (by positivity) (mass i im)
        prev (depth i im)
  have rec := slow_relative_sieve_iteration S Q P k H E δ (fun _=>8)
    hp ep dn (fun _=>by norm_num) pr sep ss qs hs es
    (fun i=>by simpa only [show (8:ℝ)+2=10 by norm_num] using ds i) base m d dp free
  have bound : δ m≤Real.exp (-90*ell) := by simpa using delta m le_rfl
  have a := mul_le_mul_of_nonneg_left bound (hp m)
  have b := div_le_div_of_nonneg_right a (Nat.cast_nonneg (α := ℝ) d)
  calc
    _ ≤ _ := rec
    _ ≤ Real.exp (-90*ell)*(H m/d)+H m*Real.exp (-90*ell)/d :=
      add_le_add rounding b
    _ = _ := by ring


/-- §3 (3), absorb the accumulated absolute divisor-count error at the
actual cutoff U and window length H ≥ U^(200 log B), using the proved
Mertens product lower bound. Here ell = log B. -/
theorem slow_sieve_arithmetic_floor_absorption
    (P : ℕ → Finset ℕ) (k : ℕ → ℕ) (m U : ℕ) (H ell : ℝ)
    (hu : 2≤U) (vl : 20≤Real.log (U:ℝ)) (el : 20≤ell)
    (depth : ∀ i<m, (k i:ℝ)≤64*ell+24*(i:ℝ)+101)
    (size : ∀ i<m, Real.log (((P i).card:ℝ)+1)≤
      (5/4)*Real.log (U:ℝ)/(2:ℝ)^i)
    (length : Real.exp (200*ell*Real.log (U:ℝ))≤H) :
    (∏ i∈range m,(((P i).card:ℝ)+1)^k i)≤
      Real.exp (-90*ell)*(H*(∏ p∈primesTo U, (1-1/(p:ℝ)))) := by
  let V := Real.log (U:ℝ)
  let C := 1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2
  have v : 20≤V := vl
  have lp : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have lo : (1/2:ℝ)≤Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
    rw [Real.log_div one_ne_zero (by norm_num),Real.log_one] at h
    linarith
  have hi : Real.log (2:ℝ)≤1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have l4 : Real.log (4:ℝ)=2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
  have q : Real.log (4:ℝ)/Real.log 2=2 := by
    rw [l4,mul_div_assoc,div_self lp.ne',mul_one]
  have ll : -Real.log (Real.log 2)≤1 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<1/2) lo
    rw [Real.log_div one_ne_zero (by norm_num),Real.log_one] at h
    linarith
  have q2 : (2:ℝ)/Real.log 2≤4 := (div_le_iff₀ lp).mpr (by linarith)
  have c : C≤8 := by dsimp [C]; rw [q]; linarith
  have vp : 0<V := by linarith
  have vh : Real.log V≤V/2 := by
    have h := Real.log_le_sub_one_of_pos (show 0<V/2 by positivity)
    rw [Real.log_div vp.ne' (by norm_num)] at h
    linarith
  have mert := prime_mertens_product_lower U hu
  change 1/V≤Real.exp C*(∏ p∈primesTo U, (1-1/(p:ℝ))) at mert
  have dens : Real.exp (-V)≤∏ p∈primesTo U, (1-1/(p:ℝ)) := by
    calc
      _ ≤ Real.exp (-C-Real.log V) := Real.exp_le_exp.mpr (by linarith)
      _ = (1/V)/Real.exp C := by
        rw [Real.exp_sub,Real.exp_neg,Real.exp_log vp]
        ring
      _ ≤ _ := (div_le_iff₀ (Real.exp_pos C)).mpr (by simpa [mul_comm] using mert)
  have hp : 0≤H := (Real.exp_pos _).le.trans length
  calc
    _ ≤ Real.exp (180*ell*V) :=
      slow_sieve_floor_budget P k m V ell vp.le el depth size
    _ ≤ Real.exp (-90*ell+200*ell*V-V) := Real.exp_le_exp.mpr (by
      nlinarith [mul_nonneg (show 0≤ell-20 by linarith) (show 0≤V-20 by linarith)])
    _ = Real.exp (-90*ell)*(Real.exp (200*ell*V)*Real.exp (-V)) := by
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul length dens (Real.exp_pos _).le hp) (Real.exp_pos _).le



/-- §3 (3), instantiate the block recurrence on the actual shifted integer
window, with the Euler product of all primes up to U. The bands are
processed from the smallest to the largest. -/
theorem slow_sieve_actual_window_of_bands
    (P : ℕ → Finset ℕ) (k : ℕ → ℕ) (m U s M : ℕ) (ell : ℝ)
    (hu : 2≤U) (vl : 20≤Real.log (U:ℝ)) (el : 20≤ell)
    (pr : ∀ i p, p∈P i → p.Prime)
    (dis : ∀ i j, i≠j → Disjoint (P i) (P j))
    (cover : (range m).biUnion P=primesTo U)
    (mass : ∀ i<m, reciprocalMass (P i)≤10)
    (depth : ∀ i<m,64*ell+24*((m-(i+1):ℕ):ℝ)+100≤k i)
    (upper : ∀ i<m, (k (m-1-i):ℝ)≤64*ell+24*(i:ℝ)+101)
    (size : ∀ i<m, Real.log (((P (m-1-i)).card:ℝ)+1)≤
      (5/4)*Real.log (U:ℝ)/(2:ℝ)^i)
    (length : Real.exp (200*ell*Real.log (U:ℝ))≤M) :
    |((siftRows (window s M) (primesTo U)).card:ℝ)-
        M*(∏ p∈primesTo U,(1-1/(p:ℝ)))|≤
      2*Real.exp (-90*ell)*(M*(∏ p∈primesTo U,(1-1/(p:ℝ)))) := by
  classical
  let Q : ℕ → Finset ℕ := fun i => (range i).biUnion P
  let S : ℕ → Finset ℕ := fun i => siftRows (window s M) (Q i)
  let L : ℕ → ℝ := fun i => M*sieveProd (Q i) (-1)
  let E : ℕ → ℝ := fun i => ∏ j∈range i,(((P j).card:ℝ)+1)^k j
  let δ : ℕ → ℝ := Nat.rec (0:ℝ) (fun i a =>
    a*Real.exp (3*reciprocalMass (P i))+
      Real.exp (10*reciprocalMass (P i))/(8:ℝ)^k i)
  have qs : ∀ i, Q (i+1)=Q i ∪ P i := by
    intro i
    ext p
    simp only [Q,mem_biUnion,mem_union,mem_range]
    constructor
    · rintro ⟨j,hj,hp⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
      · exact Or.inl ⟨j,h,hp⟩
      · exact Or.inr hp
    · rintro (⟨j,hj,hp⟩|hp)
      · exact ⟨j,by omega,hp⟩
      · exact ⟨i,by omega,hp⟩
  have qpr : ∀ i p, p∈Q i → p.Prime := by
    intro i p hp
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hp
    exact pr j p hj
  have dq : ∀ i, Disjoint (P i) (Q i) := by
    intro i
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨j,hj,hjp⟩ := mem_biUnion.mp hq
    have hj' := mem_range.mp hj
    exact disjoint_left.mp (dis i j (by omega)) hp hjp
  have sep : ∀ i,∀ p∈P i,∀ q∈Q i,Nat.Coprime p q := by
    intro i p hp q hq
    apply (Nat.coprime_primes (pr i p hp) (qpr i q hq)).mpr
    intro h
    subst q
    exact disjoint_left.mp (dq i) hp hq
  have ss : ∀ i, S (i+1)=siftRows (S i) (P i) := by
    intro i
    ext a
    simp only [S,qs,siftRows,mem_filter,mem_union]
    constructor
    · rintro ⟨ha,h⟩
      exact ⟨⟨ha,fun q hq=>h q (Or.inl hq)⟩,fun p hp=>h p (Or.inr hp)⟩
    · rintro ⟨⟨ha,hq⟩,hp⟩
      exact ⟨ha,fun p h=>h.elim (hq p) (hp p)⟩
  have hs : ∀ i, L (i+1)=L i*sieveProd (P i) (-1) := by
    intro i
    simp only [L,qs,sieveProd,prod_union (dq i).symm,mul_assoc]
  have es : ∀ i, E (i+1)=E i*(((P i).card:ℝ)+1)^k i := by
    intro i
    simp only [E,prod_range_succ]
  have ds : ∀ i, δ (i+1)=δ i*Real.exp (3*reciprocalMass (P i))+
      Real.exp (10*reciprocalMass (P i))/(8:ℝ)^k i := by
    intro i
    rfl
  have dz : δ 0=0 := rfl
  have hp : ∀ i, 0≤L i := by
    intro i
    apply mul_nonneg (Nat.cast_nonneg _)
    unfold sieveProd
    apply prod_nonneg
    intro p hp
    have p1 : (1:ℝ)≤p := by exact_mod_cast (qpr i p hp).pos
    rw [neg_div,←sub_eq_add_neg]
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr p1)
  have ep : ∀ i, 0≤E i := by
    intro i
    dsimp [E]
    positivity
  have dn : ∀ i, 0≤δ i := by
    intro i
    induction i with
    | zero => rw [dz]
    | succ i ih => rw [ds i]; positivity
  have base : ∀ d : ℕ,0<d → (∀ q∈Q 0,Nat.Coprime d q) →
      |(countLevel (S 0) d:ℝ)-L 0/d|≤E 0+L 0*δ 0/d := by
    intro d dp _
    have q0 : Q 0=∅ := by simp [Q]
    have s0 : S 0=window s M := by simp [S,q0,siftRows]
    have l0 : L 0=M := by simp [L,q0,sieveProd]
    have e0 : E 0=1 := by simp [E]
    rw [s0,l0,e0,dz,mul_zero,zero_div,add_zero]
    obtain ⟨a,b⟩ := countLevel_window_error s M d dp
    have dr : (0:ℝ)<d := by exact_mod_cast dp
    have lo : (M:ℝ)/d≤((M/d:ℕ):ℝ)+1 := by
      rw [div_le_iff₀ dr]
      exact_mod_cast (Nat.lt_mul_div_succ M dp).le.trans_eq (Nat.mul_comm _ _)
    have hi : ((M/d:ℕ):ℝ)≤(M:ℝ)/d :=
      (le_div_iff₀ dr).mpr (by exact_mod_cast Nat.div_mul_le_self M d)
    have x : ((M/d:ℕ):ℝ)≤(countLevel (window s M) d:ℝ) := by exact_mod_cast a
    have y : (countLevel (window s M) d:ℝ)≤((M/d:ℕ):ℝ)+1 := by exact_mod_cast b
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have flip : (∏ i∈range m,(((P (m-1-i)).card:ℝ)+1)^k (m-1-i))=E m := by
    dsimp [E]
    apply prod_bij (fun i _=>m-1-i)
    · intro i hi
      have h := mem_range.mp hi
      exact mem_range.mpr (by omega)
    · intro i hi j hj h
      have a := mem_range.mp hi
      have b := mem_range.mp hj
      omega
    · intro j hj
      have h := mem_range.mp hj
      exact ⟨m-1-j,mem_range.mpr (by omega),by omega⟩
    · intro i _
      rfl
  have qc : Q m=primesTo U := cover
  have lc : L m=M*(∏ p∈primesTo U,(1-1/(p:ℝ))) := by
    simp only [L,qc,sieveProd,neg_div,←sub_eq_add_neg]
  have rounding : E m≤Real.exp (-90*ell)*(L m/1) := by
    rw [←flip,div_one,lc]
    exact slow_sieve_arithmetic_floor_absorption (fun i=>P (m-1-i))
      (fun i=>k (m-1-i)) m U M ell hu vl el upper size length
  have rec := slow_sieve_block_relative_error S Q P k L E δ m 1 ell
    (by linarith) hp ep dn pr sep ss qs hs es ds base dz mass depth
    (by decide) (fun q _=>Nat.coprime_one_left q) (by simpa using rounding)
  have sc : S m=siftRows (window s M) (primesTo U) := by simp only [S,qc]
  simpa [sc,lc,countLevel] using rec



/-- §3 (3), the full U-rough count on an actual shifted integer window
at the slow-deficit scale. The dyadic blocks and ceiling depths are
constructed from U and ell, not supplied as hypotheses. -/
theorem slow_sieve_integer_window (U s M : ℕ) (ell : ℝ)
    (hu : 2 ≤ U) (vl : 20 ≤ Real.log (U:ℝ)) (el : 20 ≤ ell)
    (length : Real.exp (200*ell*Real.log (U:ℝ)) ≤ M) :
    |((siftRows (window s M) (primesTo U)).card:ℝ)-
        M*(∏ p∈primesTo U,(1-1/(p:ℝ)))|≤
      2*Real.exp (-90*ell)*(M*(∏ p∈primesTo U,(1-1/(p:ℝ)))) := by
  classical
  let V := Real.log (U:ℝ)
  have vlarge : 20 ≤ V := vl
  have pow_bound : ∀ n : ℕ, (n:ℝ)+1 ≤ (2:ℝ)^n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith [Nat.cast_nonneg (α:=ℝ) n]
  have existsN : ∃ j : ℕ, V/(2:ℝ)^j ≤ 40 := by
    obtain ⟨j,hj⟩ := exists_nat_gt V
    refine ⟨j,(div_le_iff₀ (by positivity)).mpr ?_⟩
    linarith [pow_bound j,Nat.cast_nonneg (α:=ℝ) j]
  let j := Nat.find existsN
  have jhi : V/(2:ℝ)^j ≤ 40 := Nat.find_spec existsN
  have jlo : 20 ≤ V/(2:ℝ)^j := by
    by_cases hz : j=0
    · simpa [hz] using vlarge
    · have h : ¬V/(2:ℝ)^(j-1) ≤ 40 := by
        intro h
        have hmin := Nat.find_min' existsN h
        change j ≤ j-1 at hmin
        omega
      rw [show j=(j-1)+1 by omega,pow_succ,←div_div]
      linarith [lt_of_not_ge h]
  let m := j+1
  let A : ℕ → ℝ := fun i=>V/(2:ℝ)^(j-i)
  have amono : Monotone A := by
    intro i k hik
    dsimp [A]
    apply div_le_div_of_nonneg_left (by linarith) (by positivity)
    have h : j-k ≤ j-i := by omega
    gcongr <;> norm_num
  have alarge (i : ℕ) : 20 ≤ A i := by
    have h : 20 ≤ A 0 := by simpa [A] using jlo
    exact h.trans (amono (Nat.zero_le i))
  have asmall : A 0 ≤ 40 := by simpa [A] using jhi
  have aprev (i : ℕ) (hi : 0 < i) (hm : i < m) : A (i-1)=A i/2 := by
    have h : j-(i-1)=(j-i)+1 := by dsimp [m] at hm; omega
    dsimp [A]
    rw [h,pow_succ,div_div]
  let P : ℕ → Finset ℕ := fun i=>if i < m then
    (primesTo U).filter (fun p=>Real.log p ≤ A i ∧ (i=0 ∨ A (i-1) < Real.log p))
    else ∅
  have memP (i p : ℕ) : p∈P i ↔ i < m ∧ p∈primesTo U ∧
      Real.log p ≤ A i ∧ (i=0 ∨ A (i-1) < Real.log p) := by
    by_cases h : i < m <;> simp [P,h]
  have pr : ∀ i p, p∈P i → p.Prime := by
    intro i p hp
    exact (mem_filter.mp ((memP i p).mp hp).2.1).2
  have dis : ∀ i k, i≠k → Disjoint (P i) (P k) := by
    intro i k ne
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨hi,_,upi,loi⟩ := (memP i p).mp hp
    obtain ⟨hk,_,upk,lok⟩ := (memP k p).mp hq
    rcases lt_or_gt_of_ne ne with hik|hki
    · have h : i ≤ k-1 := by omega
      exact (not_lt_of_ge (upi.trans (amono h))) (lok.resolve_left (by omega))
    · have h : k ≤ i-1 := by omega
      exact (not_lt_of_ge (upk.trans (amono h))) (loi.resolve_left (by omega))
  have cover : (range m).biUnion P=primesTo U := by
    ext p
    constructor
    · intro hp
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
      exact ((memP i p).mp hi).2.1
    · intro hp
      have pp := (mem_filter.mp hp).2
      have pu := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)
      have lu := Real.log_le_log (by exact_mod_cast pp.pos : (0:ℝ) < p)
        (by exact_mod_cast pu : (p:ℝ) ≤ U)
      have ex : ∃ i : ℕ, i < m ∧ Real.log p ≤ A i :=
        ⟨j,by dsimp [m]; omega,by simpa [A,V] using lu⟩
      let i := Nat.find ex
      have spec : i < m ∧ Real.log p ≤ A i := Nat.find_spec ex
      have low : i=0 ∨ A (i-1) < Real.log p := by
        by_cases iz : i=0
        · exact Or.inl iz
        · right
          apply lt_of_not_ge
          intro h
          have hmin := Nat.find_min' ex
            (show i-1 < m ∧ Real.log p ≤ A (i-1) from ⟨by have := spec.1; omega,h⟩)
          change i ≤ i-1 at hmin
          omega
      exact mem_biUnion.mpr ⟨i,mem_range.mpr spec.1,(memP i p).mpr ⟨spec.1,hp,spec.2,low⟩⟩
  have mass : ∀ i < m, reciprocalMass (P i) ≤ 10 := by
    intro i hi
    apply slow_dyadic_log_band_mass (P i) (A i) (alarge i)
      (fun p hp=>⟨pr i p hp,((memP i p).mp hp).2.2.1⟩)
    by_cases iz : i=0
    · left
      simpa [iz] using asmall
    · right
      intro p hp
      have h := ((memP i p).mp hp).2.2.2.resolve_left iz
      rw [aprev i (by omega) hi] at h
      exact h
  let k : ℕ → ℕ := fun i=>⌈64*ell+24*((m-(i+1):ℕ):ℝ)+100⌉₊
  have depth : ∀ i < m,64*ell+24*((m-(i+1):ℕ):ℝ)+100 ≤ k i :=
    fun i _=>Nat.le_ceil _
  have upper : ∀ i < m, (k (m-1-i):ℝ) ≤ 64*ell+24*(i:ℝ)+101 := by
    intro i hi
    have e : m-(m-1-i+1)=i := by omega
    dsimp [k]
    rw [e]
    have h := Nat.ceil_lt_add_one
      (show 0 ≤ 64*ell+24*(i:ℝ)+100 by linarith [Nat.cast_nonneg (α:=ℝ) i])
    linarith
  have cardbound (i : ℕ) : Real.log (((P i).card:ℝ)+1) ≤ (5/4)*A i := by
    have sub : P i⊆Icc 1 ⌊Real.exp (A i)⌋₊ := by
      intro p hp
      have pp := pr i p hp
      have pl := ((memP i p).mp hp).2.2.1
      exact mem_Icc.mpr ⟨pp.pos,Nat.le_floor ((Real.log_le_iff_le_exp
        (by exact_mod_cast pp.pos : (0:ℝ) < p)).mp pl)⟩
    have c := card_le_card sub
    simp at c
    have cr : ((P i).card:ℝ) ≤ Real.exp (A i) :=
      (Nat.cast_le.mpr c).trans (Nat.floor_le (Real.exp_pos _).le)
    have ea : 1 ≤ Real.exp (A i) := Real.one_le_exp_iff.mpr (by linarith [alarge i])
    have e1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have b : ((P i).card:ℝ)+1 ≤ Real.exp (A i+1) := by
      rw [Real.exp_add]
      exact (show ((P i).card:ℝ)+1 ≤ Real.exp (A i)*2 by linarith).trans
        (mul_le_mul_of_nonneg_left e1 (Real.exp_pos _).le)
    have l := (Real.log_le_iff_le_exp (by positivity : 0 < ((P i).card:ℝ)+1)).mpr b
    linarith [alarge i]
  have size : ∀ i < m, Real.log (((P (m-1-i)).card:ℝ)+1)≤
      (5/4)*Real.log (U:ℝ)/(2:ℝ)^i := by
    intro i hi
    have h : j-(m-1-i)=i := by dsimp [m] at *; omega
    have cb := cardbound (m-1-i)
    dsimp [A,V] at cb
    rw [h] at cb
    simpa only [←mul_div_assoc] using cb
  exact slow_sieve_actual_window_of_bands P k m U s M ell hu vl el
    pr dis cover mass depth upper size length

/-- §3 (3). Reserve 1/100 in the depth parameter for rounding the window.
The loss exp(9/10) is absolute and independent of the shift. -/
theorem slow_sieve_real_window (U : ℕ) (z H ell : ℝ)
    (hu : 2 ≤ U) (vl : 20 ≤ Real.log (U:ℝ)) (el : 21 ≤ ell)
    (zp : 0 ≤ z) (length : Real.exp (200*ell*Real.log (U:ℝ)) ≤ H) :
    let V := ∏ p∈primesTo U, (1-1/(p:ℝ))
    |((siftRows (Ioc ⌊z⌋₊ ⌊z+H⌋₊) (primesTo U)).card:ℝ) - H*V| ≤
      5*Real.exp (9/10)*Real.exp (-90*ell)*(H*V) := by
  let d := ell - 1/100
  have dl : 20 ≤ d := by dsimp [d]; linarith
  have hp := (Real.exp_pos _).trans_le length
  let M := ⌊z+H⌋₊ - ⌊z⌋₊
  have le := Nat.floor_mono (show z ≤ z+H by linarith)
  have eq : (M:ℝ) = (⌊z+H⌋₊:ℝ) - ⌊z⌋₊ := Nat.cast_sub le
  have e : |(M:ℝ)-H| ≤ 1 := by
    rw [eq]
    have a := Nat.floor_le zp
    have b := Nat.floor_le (show 0 ≤ z+H by linarith)
    have c := Nat.lt_floor_add_one z
    have f := Nat.lt_floor_add_one (z+H)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have big : 1 ≤ Real.exp (200*d*Real.log (U:ℝ)) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (by linarith) (by linarith))
  have m : Real.exp (200*d*Real.log (U:ℝ)) ≤ M := by
    have a : 2 ≤ Real.exp (2*Real.log (U:ℝ)) := by
      linarith [Real.add_one_le_exp (2*Real.log (U:ℝ))]
    rw [show 200*ell*Real.log (U:ℝ) =
      200*d*Real.log (U:ℝ)+2*Real.log (U:ℝ) by dsimp [d]; ring, Real.exp_add] at length
    nlinarith [(abs_le.mp e).1]
  have h := slow_sieve_integer_window U ⌊z⌋₊ M d hu vl dl m
  have w : window ⌊z⌋₊ M = Ioc ⌊z⌋₊ ⌊z+H⌋₊ := by
    unfold window M
    rw [Nat.add_sub_of_le le]
  rw [w] at h
  let V := ∏ p∈primesTo U, (1-1/(p:ℝ))
  have vp : 0 ≤ V := by
    apply prod_nonneg
    intro p hq
    have pp : p.Prime := (mem_filter.mp hq).2
    have po : (1:ℝ) ≤ p := by exact_mod_cast pp.pos
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr po)
  have u : 1 ≤ Real.exp (-90*d)*H := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left length (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.one_le_exp_iff]
    dsimp [d]
    nlinarith
  have h1 : 1 ≤ H := (Real.one_le_exp_iff.mpr
    (show 0 ≤ 200*ell*Real.log (U:ℝ) by nlinarith)).trans length
  have v : (M:ℝ) ≤ 2*H := by linarith [(abs_le.mp e).2]
  dsimp only
  refine (abs_sub_le _ ((M:ℝ)*V) _).trans (le_trans (add_le_add h (le_refl _)) ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg vp, mul_assoc (5:ℝ), ← Real.exp_add,
    show 9/10 + -90*ell = -90*d by dsimp [d]; ring]
  change 2*Real.exp (-90*d)*((M:ℝ)*V) + |(M:ℝ)-H| * V ≤ 5*Real.exp (-90*d)*(H*V)
  linarith only [mul_le_mul_of_nonneg_right e vp, mul_le_mul_of_nonneg_right u vp,
    mul_le_mul_of_nonneg_right v (mul_nonneg (Real.exp_pos (-90*d)).le vp)]

/-- The relative estimate in (3) at the real cutoff W, with ell = log B. -/
theorem slow_sieve_uniform (W z H B : ℝ)
    (wl : Real.exp 21 ≤ W) (bp : 0 < B) (bl : 21 ≤ Real.log B)
    (zp : 0 ≤ z) (length : Real.exp (200*Real.log B*Real.log W) ≤ H) :
    let V := ∏ p∈primesTo ⌊W⌋₊, (1-1/(p:ℝ))
    |((siftRows (Ioc ⌊z⌋₊ ⌊z+H⌋₊) (primesTo ⌊W⌋₊)).card:ℝ) - H*V| ≤
      5*Real.exp (9/10)*(B^90)⁻¹*(H*V) := by
  have wp := (Real.exp_pos _).trans_le wl
  have f : Real.exp 20 ≤ (⌊W⌋₊:ℝ) := by
    rw [show (21:ℝ) = 20+1 by norm_num, Real.exp_add] at wl
    nlinarith [Real.add_one_le_exp 1, Real.add_one_le_exp 20, Nat.lt_floor_add_one W]
  have hu : 2 ≤ ⌊W⌋₊ := by
    have h : (2:ℝ) ≤ ⌊W⌋₊ := by linarith [Real.add_one_le_exp 20]
    exact_mod_cast h
  have fp := (Real.exp_pos _).trans_le f
  have vl := (Real.le_log_iff_exp_le fp).mpr f
  have len := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.log_le_log fp (Nat.floor_le wp.le)) (show 0 ≤ 200*Real.log B by linarith))).trans length
  have h := slow_sieve_real_window ⌊W⌋₊ z H (Real.log B) hu vl bl zp len
  have e : Real.exp (-90*Real.log B) = (B^90)⁻¹ := by
    rw [neg_mul, Real.exp_neg, show (90:ℝ) = ((90:ℕ):ℝ) by norm_num,
      Real.exp_nat_mul, Real.exp_log bp]
  rw [e] at h
  exact h

theorem slow_sieve_error_half (ell : ℝ) (el : 21 ≤ ell) :
    5*Real.exp (9/10)*Real.exp (-90*ell) ≤ 1/2 := by
  rw [mul_assoc, ← Real.exp_add, show 9/10 + -90*ell = -(90*ell-9/10) by ring, Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  linarith [Real.add_one_le_exp (90*ell-9/10)]

/-- Fixed-depth lower estimate of §3 (3), with c₀ = 4200. -/
theorem slow_sieve_fixed_lower (U : ℕ) (z H : ℝ)
    (hu : 2 ≤ U) (vl : 20 ≤ Real.log (U:ℝ)) (zp : 0 ≤ z)
    (length : Real.exp (4200*Real.log (U:ℝ)) ≤ H) :
    (1/2)*(H*(∏ p∈primesTo U, (1-1/(p:ℝ)))) ≤
      ((siftRows (Ioc ⌊z⌋₊ ⌊z+H⌋₊) (primesTo U)).card:ℝ) := by
  have a := slow_sieve_real_window U z H 21 hu vl (by norm_num) zp
    (by rw [show (200:ℝ)*21 = 4200 by norm_num]; exact length)
  have vp : 0 ≤ ∏ p∈primesTo U, (1-1/(p:ℝ)) := by
    apply prod_nonneg
    intro p hq
    have pp : p.Prime := (mem_filter.mp hq).2
    have po : (1:ℝ) ≤ p := by exact_mod_cast pp.pos
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr po)
  dsimp only at a
  have b := mul_le_mul_of_nonneg_right (slow_sieve_error_half 21 (by norm_num))
    (mul_nonneg ((Real.exp_pos _).le.trans length) vp)
  linarith only [(abs_le.mp a).1, b]

/-- Exact h-profile with an external divisor d, in the original shifted window. -/
theorem slow_profile_window (s M h d U : ℕ) (ell : ℝ)
    (hp : 0 < h) (dp : 0 < d) (free : ∀ p ∈ primesTo U, ¬p ∣ d)
    (hu : 2 ≤ U) (vl : 20 ≤ Real.log (U:ℝ)) (el : 21 ≤ ell)
    (length : Real.exp (200*ell*Real.log (U:ℝ)) ≤ (M:ℝ)/↑(h*d)) :
    let V := ∏ p∈primesTo U, (1-1/(p:ℝ))
    let S := (window s M).filter (fun b => h*d ∣ b ∧ ∀ p ∈ primesTo U, ¬ p ∣ b/h)
    |(S.card:ℝ) - (M:ℝ)/↑(h*d)*V| ≤
      5*Real.exp (9/10)*Real.exp (-90*ell)*((M:ℝ)/↑(h*d)*V) := by
  have kp := Nat.mul_pos hp dp
  have kr : (0:ℝ) < ↑(h*d) := by exact_mod_cast kp
  have fl (x : ℕ) : ⌊(x:ℝ)/↑(h*d)⌋₊ = x/(h*d) := by
    apply le_antisymm
    · apply (Nat.le_div_iff_mul_le kp).mpr
      have b := (le_div_iff₀ kr).mp (Nat.floor_le
        (show 0 ≤ (x:ℝ)/↑(h*d) by positivity))
      exact_mod_cast b
    · apply Nat.le_floor
      apply (le_div_iff₀ kr).mpr
      exact_mod_cast Nat.div_mul_le_self x (h*d)
  have a := slow_sieve_real_window U ((s:ℝ)/↑(h*d)) ((M:ℝ)/↑(h*d)) ell
    hu vl el (by positivity) length
  dsimp only at a ⊢
  rw [← add_div, ← Nat.cast_add, fl, fl] at a
  rw [anchor_exact_profile_quotient s M h d (primesTo U) hp dp
    (fun p hq => (mem_filter.mp hq).2) free]
  exact a

/-- Uniform comparison for both d = 1 and external prime divisibility. -/
theorem slow_profile_transfer (s M h d U : ℕ) (ell : ℝ)
    (hp : 0 < h) (dp : 0 < d) (free : ∀ p ∈ primesTo U, ¬p ∣ d)
    (hu : 2 ≤ U) (vl : 20 ≤ Real.log (U:ℝ)) (el : 21 ≤ ell)
    (length : Real.exp (200*ell*Real.log (U:ℝ)) ≤ (M:ℝ)/↑(h*d)) :
    let S := fun r => (window r M).filter (fun b => h*d ∣ b ∧ ∀ p ∈ primesTo U, ¬ p ∣ b/h)
    ((S 0).card:ℝ) ≤ (1+4*(5*Real.exp (9/10)*Real.exp (-90*ell)))*(S s).card := by
  have a := slow_profile_window 0 M h d U ell hp dp free hu vl el length
  have b := slow_profile_window s M h d U ell hp dp free hu vl el length
  dsimp only at a b ⊢
  have vp : 0 ≤ ∏ p∈primesTo U, (1-1/(p:ℝ)) := by
    apply prod_nonneg
    intro p hq
    have pp : p.Prime := (mem_filter.mp hq).2
    have po : (1:ℝ) ≤ p := by exact_mod_cast pp.pos
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr po)
  refine slow_relative_count_comparison _ _ _ _ (by positivity)
    (slow_sieve_error_half ell el) (mul_nonneg ((Real.exp_pos _).le.trans length) vp) ?_ ?_
  · linarith only [(abs_le.mp a).2]
  · linarith only [(abs_le.mp b).1]

/-- Every positive row belongs to exactly one full small-prime profile. -/
theorem slow_exact_profile_partition (U b : ℕ) (bp : 0 < b) :
    ∃! h : ℕ, 0 < h ∧ h ∣ b ∧
      (∀ p : ℕ, p.Prime → p ∣ h → p ∈ primesTo U) ∧
      (∀ p ∈ primesTo U, ¬p ∣ b/h) := by
  classical
  let smooth := fun h : ℕ => ∀ p : ℕ, p.Prime → p ∣ h → p ∈ primesTo U
  let F := b.divisors.filter smooth
  have one : 1 ∈ F := by
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, bp.ne'⟩, ?_⟩
    intro p pp pd
    exact (pp.not_dvd_one pd).elim
  have ne : F.Nonempty := ⟨1,one⟩
  let h := F.max' ne
  have hm : h ∈ F := max'_mem F ne
  obtain ⟨hd,hs⟩ := mem_filter.mp hm
  have div := (Nat.mem_divisors.mp hd).1
  have hp : 0 < h := Nat.pos_of_dvd_of_pos div bp
  have clean : ∀ p ∈ primesTo U, ¬p ∣ b/h := by
    intro p pU pd
    have pp : p.Prime := (mem_filter.mp pU).2
    have mem : h*p ∈ F := by
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_,bp.ne'⟩,?_⟩
      · have d := Nat.mul_dvd_mul_left h pd
        rwa [Nat.mul_div_cancel' div] at d
      · intro q qp qd
        rcases qp.dvd_mul.mp qd with qh|qpp
        · exact hs q qp qh
        · rwa [(Nat.prime_dvd_prime_iff_eq qp pp).mp qpp]
    have le : h*p ≤ h := le_max' F _ mem
    exact (not_lt_of_ge le) (by simpa using Nat.mul_lt_mul_of_pos_left pp.one_lt hp)
  refine ⟨h,⟨hp,div,hs,clean⟩,?_⟩
  rintro k ⟨kp,kd,ks,kc⟩
  have km : k ∈ F := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨kd,bp.ne'⟩,ks⟩
  have cop : h.Coprime (b/k) := by
    by_contra no
    obtain ⟨p,pp,ph,pk⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
    exact kc p (hs p pp ph) pk
  have hk : h ∣ k := cop.dvd_of_dvd_mul_left (by rw [Nat.div_mul_cancel kd]; exact div)
  exact le_antisymm (le_max' F _ km) (Nat.le_of_dvd kp hk)

/-- Restricting the source to retained rows costs nothing in the count comparison. -/
theorem slow_retained_profile_counts (A : Finset ℕ) (s M h d U : ℕ) (ell : ℝ)
    (bank : A ⊆ window 0 M) (hp : 0 < h) (dp : 0 < d)
    (cop : h.Coprime d) (free : ∀ p ∈ primesTo U, ¬p ∣ d)
    (hu : 2 ≤ U) (vl : 20 ≤ Real.log (U:ℝ)) (el : 21 ≤ ell)
    (length : Real.exp (200*ell*Real.log (U:ℝ)) ≤ (M:ℝ)/↑(h*d)) :
    let S := fun X : Finset ℕ => X.filter (fun b => h ∣ b ∧ ∀ p ∈ primesTo U, ¬ p ∣ b/h)
    (((S A).filter (d ∣ ·)).card:ℝ) ≤
      (1+4*(5*Real.exp (9/10)*Real.exp (-90*ell)))*
      (((S (window s M)).filter (d ∣ ·)).card:ℝ) := by
  let S := fun X : Finset ℕ => X.filter (fun b => h ∣ b ∧ ∀ p ∈ primesTo U, ¬ p ∣ b/h)
  have eq (X : Finset ℕ) : (S X).filter (d ∣ ·) =
      X.filter (fun b => h*d ∣ b ∧ ∀ p ∈ primesTo U, ¬p ∣ b/h) := by
    ext b
    simp only [S, mem_filter]
    constructor
    · rintro ⟨⟨bx,bh,bc⟩,bd⟩
      exact ⟨bx,cop.mul_dvd_of_dvd_of_dvd bh bd,bc⟩
    · rintro ⟨bx,bhd,bc⟩
      exact ⟨⟨bx,(dvd_mul_right h d).trans bhd,bc⟩,(dvd_mul_left d h).trans bhd⟩
  change (((S A).filter (d ∣ ·)).card:ℝ) ≤ _ * (((S (window s M)).filter (d ∣ ·)).card:ℝ)
  rw [eq,eq]
  refine le_trans ?_ (slow_profile_transfer s M h d U ell hp dp free hu vl el length)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro b hb
  exact mem_filter.mpr ⟨bank (mem_filter.mp hb).1,(mem_filter.mp hb).2⟩

/-- §3 (4) with arithmetic profiles and both count estimates discharged. -/
theorem slow_saturated_arithmetic_sum (A F : Finset ℕ) (r M U : ℕ) (ell : ℝ)
    (P : ℕ → Finset ℕ) (Z z s : ℕ → ℝ) (C n B : ℝ)
    (bank : A ⊆ window 0 M) (hu : 2 ≤ U) (vl : 20 ≤ Real.log (U:ℝ)) (el : 21 ≤ ell)
    (hp : ∀ h ∈ F, 0 < h)
    (smooth : ∀ h ∈ F, ∀ p : ℕ, p.Prime → p ∣ h → p ∈ primesTo U)
    (extp : ∀ h ∈ F, ∀ p ∈ P h, p.Prime ∧ p ∉ primesTo U)
    (len : ∀ h ∈ F, Real.exp (200*ell*Real.log (U:ℝ)) ≤ (M:ℝ)/h)
    (plen : ∀ h ∈ F, ∀ p ∈ P h, Real.exp (200*ell*Real.log (U:ℝ)) ≤ (M:ℝ)/↑(h*p))
    (sat : ∀ h ∈ F, 1 ≤ s h)
    (zp : ∀ h ∈ F, ∀ p ∈ P h, 0 ≤ z p)
    (entropy : (∑ b ∈ window r M, max (Z b-1) 0) ≤ C*n*B) :
    let S := fun (X : Finset ℕ) (h : ℕ) =>
      X.filter (fun b => h ∣ b ∧ ∀ p ∈ primesTo U, ¬p ∣ b/h)
    (∀ h ∈ F, ∀ a ∈ S A h,
      Z a ≤ s h + (∑ p ∈ P h, if p ∣ a then z p else 0) + 1) →
    (∀ h ∈ F, ∀ b ∈ S (window r M) h,
      s h + (∑ p ∈ P h, if p ∣ b then z p else 0) ≤ Z b) →
    (∑ h ∈ F, ∑ a ∈ S A h, Z a) -
      (∑ h ∈ F, ∑ b ∈ S (window r M) h, max (Z b-1) 0) ≤
      2*(∑ h ∈ F, ((S A h).card:ℝ)) +
        4*(5*Real.exp (9/10)*Real.exp (-90*ell))*(C*n*B) := by
  intro S src tgt
  refine slow_saturated_profile_sum F (S A) (S (window r M)) P Z z s _ C n B
    (by positivity) sat zp src tgt ?_ ?_ ?_
  · intro h hh
    have a := slow_retained_profile_counts A r M h 1 U ell bank (hp h hh) (by decide)
      (Nat.coprime_one_right _) (fun p pq => (show p.Prime from (mem_filter.mp pq).2).not_dvd_one)
      hu vl el (by simpa only [mul_one] using len h hh)
    simpa [S] using a
  · intro h hh p pq
    obtain ⟨pp,outside⟩ := extp h hh p pq
    have cop : h.Coprime p :=
      (pp.coprime_iff_not_dvd.mpr (fun d => outside (smooth h hh p pp d))).symm
    have free : ∀ q ∈ primesTo U, ¬q ∣ p := by
      intro q qu qd
      have qp : q.Prime := (mem_filter.mp qu).2
      exact outside ((Nat.prime_dvd_prime_iff_eq qp pp).mp qd ▸ qu)
    exact slow_retained_profile_counts A r M h p U ell bank (hp h hh) pp.pos cop free
      hu vl el (plen h hh p pq)
  · have dis : Set.PairwiseDisjoint (↑F : Set ℕ) (S (window r M)) := by
      intro h hh k hk ne
      apply disjoint_left.mpr
      intro b bh bk
      obtain ⟨bw,hd,hc⟩ := mem_filter.mp bh
      obtain ⟨_,kd,kc⟩ := mem_filter.mp bk
      have bp : 0 < b := lt_of_le_of_lt (Nat.zero_le r) (mem_Ioc.mp bw).1
      exact ne ((slow_exact_profile_partition U b bp).unique
        ⟨hp h hh,hd,smooth h hh,hc⟩ ⟨hp k hk,kd,smooth k hk,kc⟩)
    rw [← sum_biUnion dis]
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) entropy
    · intro b hb
      obtain ⟨h,_,bh⟩ := mem_biUnion.mp hb
      exact (mem_filter.mp bh).1
    · intro b _ _
      exact le_max_right _ _

/-- Short-interval upper estimate of §3 (3), including 1 ≤ H < 2. -/
theorem slow_sieve_short_upper (W z H : ℝ) (wp : 2 ≤ W) (zp : 0 ≤ z) (hp : 1 ≤ H) :
    ((siftRows (Ioc ⌊z⌋₊ ⌊z+H⌋₊) (primesTo ⌊W⌋₊)).card:ℝ) ≤
      144*H/Real.log (2*min W H) := by
  let T := min W H
  have t1 : 1 ≤ T := le_min (by linarith) hp
  have lp : 0 < Real.log (2*T) := Real.log_pos (by linarith)
  apply (le_div_iff₀ lp).mpr
  by_cases t2 : 2 ≤ T
  · have a := selberg_real_short_window z H T zp t2 (min_le_right W H)
      (primesTo ⌊W⌋₊) (by
        intro p pp pl
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
          (pl.trans (min_le_left W H)))),pp⟩)
    have b := (le_div_iff₀ (Real.log_pos (show 1 < T by linarith))).mp a
    have c := Real.log_le_log (show 0 < 2*T by linarith)
      (show 2*T ≤ T^2 by nlinarith)
    rw [Real.log_pow] at c
    norm_num at c
    refine le_trans (mul_le_mul_of_nonneg_left c (Nat.cast_nonneg _)) ?_
    linarith only [b]
  · have sub : siftRows (Ioc ⌊z⌋₊ ⌊z+H⌋₊) (primesTo ⌊W⌋₊) ⊆ Ioc ⌊z⌋₊ ⌊z+H⌋₊ :=
      filter_subset _ _
    have c := card_le_card sub
    simp only [Nat.card_Ioc] at c
    have a : ((⌊z+H⌋₊ - ⌊z⌋₊ : ℕ):ℝ) ≤ 2*H := by
      rw [Nat.cast_sub (Nat.floor_mono (show z ≤ z+H by linarith))]
      linarith [Nat.floor_le (show 0 ≤ z+H by linarith), Nat.lt_floor_add_one z]
    have b := (Nat.cast_le.mpr c).trans a
    have d : Real.log (2*T) ≤ 4 := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 2*T by linarith)]
    exact (mul_le_mul b d lp.le (by linarith)).trans (by linarith)

/-- The small-prime contribution is exact even at unbounded target valuations. -/
theorem slow_profile_capped_load (b h : ℕ) (Q R : Finset ℕ) (z : ℕ → ℝ)
    (bp : 0 < b) (hd : h ∣ b) (pr : ∀ p ∈ Q ∪ R, p.Prime)
    (dis : Disjoint Q R) (clean : ∀ p ∈ Q, ¬p ∣ b/h)
    (price : ∀ p ∈ R, 0 ≤ z p ∧ z p ≤ 1) :
    let Z := fun (T : Finset ℕ) (v : ℕ) =>
      ∑ p ∈ T, min (z p * (v.factorization p : ℝ)) 1
    Z Q h + (∑ p ∈ R, if p ∣ b then z p else 0) ≤ Z (Q ∪ R) b ∧
    ((∀ p ∈ R, ¬p^2 ∣ b) →
      Z (Q ∪ R) b = Z Q h + (∑ p ∈ R, if p ∣ b then z p else 0)) := by
  intro Z
  have hp := Nat.pos_of_dvd_of_pos hd bp
  have qp : b/h ≠ 0 := by
    intro e
    have a := Nat.div_mul_cancel hd
    rw [e,zero_mul] at a
    exact bp.ne' a.symm
  have small : Z Q b = Z Q h := by
    apply sum_congr rfl
    intro p pq
    have pp := pr p (mem_union_left R pq)
    have zero : (b/h).factorization p = 0 := by
      by_contra nz
      apply clean p pq
      simpa using (pp.pow_dvd_iff_le_factorization qp).mpr
        (show 1 ≤ (b/h).factorization p from Nat.pos_of_ne_zero nz)
    have eq := Nat.factorization_mul qp hp.ne'
    rw [Nat.div_mul_cancel hd] at eq
    rw [eq, Finsupp.add_apply, zero, zero_add]
  have split : Z (Q ∪ R) b = Z Q h + Z R b := by
    rw [← small]
    exact sum_union dis
  rw [split]
  have one (p : ℕ) (pq : p ∈ R) : 1 ≤ b.factorization p ↔ p ∣ b := by
    rw [← (pr p (mem_union_right Q pq)).pow_dvd_iff_le_factorization bp.ne', pow_one]
  constructor
  · apply add_le_add le_rfl
    apply sum_le_sum
    intro p pq
    obtain ⟨lo,hi⟩ := price p pq
    split_ifs with d
    · exact le_min (le_mul_of_one_le_right lo (by exact_mod_cast (one p pq).mpr d)) hi
    · exact le_min (by positivity) zero_le_one
  · intro sf
    congr 1
    apply sum_congr rfl
    intro p pq
    have pp := pr p (mem_union_right Q pq)
    have lt : b.factorization p < 2 := lt_of_not_ge
      (fun a => sf p pq ((pp.pow_dvd_iff_le_factorization bp.ne').mpr a))
    by_cases d : p ∣ b
    · have lo := (one p pq).mpr d
      rw [if_pos d, show b.factorization p = 1 by omega, Nat.cast_one, mul_one,
        min_eq_left (price p pq).2]
    · have lo := mt (one p pq).mp d
      simp [d, show b.factorization p = 0 by omega]

/-- Above N/H* there is room for at most one external prime on a retained row. -/
theorem slow_profile_tail (b h : ℕ) (R : Finset ℕ) (z : ℕ → ℝ) (N H : ℝ)
    (bp : 0 < b) (hd : h ∣ b) (bound : (↑(b/h):ℝ) ≤ N)
    (hp : 0 < H) (long : H^2 ≤ N)
    (extp : ∀ p ∈ R, p.Prime ∧ ¬p ∣ h) (cap : ∀ p ∈ R, z p ≤ 1) :
    (∑ p ∈ R, if p ∣ b then z p else 0) ≤
      (∑ p ∈ R.filter (fun p : ℕ => (p:ℝ) ≤ N/H), if p ∣ b then z p else 0) + 1 := by
  let T := (R.filter (fun p : ℕ => ¬(p:ℝ) ≤ N/H)).filter (· ∣ b)
  have pos : 0 < b/h := Nat.div_pos (Nat.le_of_dvd bp hd) (Nat.pos_of_dvd_of_pos hd bp)
  have spec (p : ℕ) (pt : p ∈ T) : p ∈ R ∧ p.Prime ∧ p ∣ b/h ∧ N/H < p := by
    obtain ⟨pq,pb⟩ := mem_filter.mp pt
    obtain ⟨pr,pl⟩ := mem_filter.mp pq
    obtain ⟨pp,ph⟩ := extp p pr
    have d : p ∣ b/h*h := by rw [Nat.div_mul_cancel hd]; exact pb
    exact ⟨pr,pp,(pp.dvd_mul.mp d).resolve_right ph,lt_of_not_ge pl⟩
  have card : T.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p pt q qt
    apply Classical.byContradiction
    intro ne
    obtain ⟨_,pp,pd,pl⟩ := spec p pt
    obtain ⟨_,qp,qd,ql⟩ := spec q qt
    have cop := pp.coprime_iff_not_dvd.mpr (mt (Nat.prime_dvd_prime_iff_eq pp qp).mp ne)
    have le : (p:ℝ)*q ≤ (↑(b/h):ℝ) := by
      exact_mod_cast Nat.le_of_dvd pos (cop.mul_dvd_of_dvd_of_dvd pd qd)
    have hq : H ≤ (q:ℝ) := le_trans ((le_div_iff₀ hp).mpr (by nlinarith)) ql.le
    have np : N < (p:ℝ)*H := (div_lt_iff₀ hp).mp pl
    exact (not_lt_of_ge (le.trans bound)) (np.trans_le
      (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)))
  have tail : (∑ p ∈ T, z p) ≤ 1 := by
    calc
      _ ≤ ∑ _p ∈ T, (1:ℝ) := sum_le_sum (fun p pt => cap p (spec p pt).1)
      _ = (T.card:ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast card
  rw [← sum_filter_add_sum_filter_not R (fun p : ℕ => (p:ℝ) ≤ N/H)]
  apply add_le_add le_rfl
  rw [← sum_filter]
  exact tail

/-- §3 (4) on retained rows. No squarefree hypothesis is made on the target.
The entropy budget uses the full source A, including discarded rows. -/
theorem slow_retained_saturation (A D F : Finset ℕ) (r M U : ℕ) (ell : ℝ) (z : ℕ → ℝ)
    (bank : A ⊆ window 0 M) (sub : D ⊆ A) (half : 2*A.card ≤ M) (ne : A.Nonempty)
    (hu : 2 ≤ U) (um : U ≤ M) (vl : 20 ≤ Real.log (U:ℝ)) (el : 21 ≤ ell)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1)
    (sf : ∀ a ∈ D, ∀ p ∈ primesTo M \ primesTo U, ¬p^2 ∣ a)
    (hp : ∀ h ∈ F, 0 < h)
    (smooth : ∀ h ∈ F, ∀ p : ℕ, p.Prime → p ∣ h → p ∈ primesTo U)
    (long : ∀ h ∈ F, Real.exp (200*ell*Real.log (U:ℝ))^2 ≤ (M:ℝ)/h) :
    let w := fun (p j : ℕ) => min (z p * (j:ℝ)) 1
    let Z := cappedLoad (primesTo M) w
    let S := fun (X : Finset ℕ) (h : ℕ) =>
      X.filter (fun b => h ∣ b ∧ ∀ p ∈ primesTo U, ¬p ∣ b/h)
    0 ≤ objective A (window r M) Z →
    (∀ h ∈ F, 1 ≤ cappedLoad (primesTo U) w h) →
    (∑ h ∈ F, ∑ a ∈ S D h, Z a) -
      (∑ h ∈ F, ∑ b ∈ S (window r M) h, max (Z b-1) 0) ≤
      2*(∑ h ∈ F, ((S D h).card:ℝ)) +
        4*(5*Real.exp (9/10)*Real.exp (-90*ell))*
          (1*(A.card:ℝ)*(Real.exp 1*8+Real.log ((M:ℝ)/A.card))) := by
  intro w Z S good sat
  let Q := primesTo U
  let R := primesTo M \ Q
  let H := Real.exp (200*ell*Real.log (U:ℝ))
  let N := fun h : ℕ => (M:ℝ)/h
  let P := fun h : ℕ => R.filter (fun p : ℕ => (p:ℝ) ≤ N h/H)
  have hi : 1 ≤ H := Real.one_le_exp_iff.mpr (mul_nonneg (by linarith) (by linarith))
  have hpos : 0 < H := Real.exp_pos _
  have incl : Q ⊆ primesTo M := by
    intro p pq
    obtain ⟨pl,pp⟩ := mem_filter.mp pq
    exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp pl)
      (Nat.succ_le_succ um)),pp⟩
  have eq : Q ∪ R = primesTo M := union_sdiff_of_subset incl
  have dis : Disjoint Q R := disjoint_left.mpr (fun _ pq pr => (mem_sdiff.mp pr).2 pq)
  have primes : ∀ p ∈ primesTo M, p.Prime := fun p pq => (mem_filter.mp pq).2
  have pr : ∀ p ∈ Q ∪ R, p.Prime := by rw [eq]; exact primes
  have cost : ∀ p ∈ R, 0 ≤ z p ∧ z p ≤ 1 := fun p pq => price p (mem_sdiff.mp pq).1
  have extp : ∀ h ∈ F, ∀ p ∈ P h, p.Prime ∧ p ∉ primesTo U := by
    intro h _ p pq
    obtain ⟨pm,pu⟩ := mem_sdiff.mp (mem_filter.mp pq).1
    exact ⟨primes p pm,pu⟩
  have size : (primesTo M).card ≤ M := by
    have inc : primesTo M ⊆ Icc 1 M := by
      intro p pq
      exact mem_Icc.mpr ⟨(primes p pq).pos,Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp pq).1)⟩
    simpa using card_le_card inc
  have ent := slow_entropy_penalty_budget M M r A (primesTo M) w (by omega) le_rfl
    primes size (by intro p _; simp [w])
    (by
      intro p pq i j ij
      exact min_le_min (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ij) (price p pq).1) le_rfl)
    (fun _ _ _ => min_le_right _ _) bank half ne good
  have len : ∀ h ∈ F, H ≤ N h := by
    intro h hh
    exact le_trans (show H ≤ H^2 by nlinarith) (long h hh)
  have plen : ∀ h ∈ F, ∀ p ∈ P h, H ≤ (M:ℝ)/↑(h*p) := by
    intro h hh p pq
    have pl : (p:ℝ) ≤ N h/H := (mem_filter.mp pq).2
    have pp : (0:ℝ) < p := by exact_mod_cast (extp h hh p pq).1.pos
    have hr : (0:ℝ) < h := by exact_mod_cast hp h hh
    have le := (le_div_iff₀ hr).mp ((le_div_iff₀ hpos).mp pl)
    rw [Nat.cast_mul, le_div_iff₀ (mul_pos hr pp)]
    linarith only [le]
  refine slow_saturated_arithmetic_sum D F r M U ell P Z z (cappedLoad Q w)
    1 A.card (Real.exp 1*8+Real.log ((M:ℝ)/A.card)) (sub.trans bank) hu vl el hp smooth
    extp len plen sat (fun _ _ p pq => (cost p (mem_filter.mp pq).1).1)
    (by rw [one_mul]; exact ent) ?_ ?_
  · intro h hh a ah
    obtain ⟨ad,hd,clean⟩ := mem_filter.mp ah
    have aw := mem_Ioc.mp (bank (sub ad))
    have ap : 0 < a := aw.1
    have val := (slow_profile_capped_load a h Q R z ap hd pr dis clean cost).2 (sf a ad)
    rw [eq] at val
    have bound : (↑(a/h):ℝ) ≤ N h := by
      apply (le_div_iff₀ (show (0:ℝ) < h by exact_mod_cast hp h hh)).mpr
      have am : a ≤ M := by simpa using aw.2
      exact_mod_cast (Nat.div_mul_le_self a h).trans am
    have tail := slow_profile_tail a h R z (N h) H ap hd bound hpos (long h hh)
      (by
        intro p pq
        obtain ⟨pm,pu⟩ := mem_sdiff.mp pq
        exact ⟨primes p pm,fun d => pu (smooth h hh p (primes p pm) d)⟩)
      (fun p pq => (cost p pq).2)
    change Z a = cappedLoad Q w h + (∑ p ∈ R, if p ∣ a then z p else 0) at val
    rw [val, add_assoc]
    exact add_le_add le_rfl tail
  · intro h _ b bh
    obtain ⟨bw,hd,clean⟩ := mem_filter.mp bh
    have bp := lt_of_le_of_lt (Nat.zero_le r) (mem_Ioc.mp bw).1
    have val := (slow_profile_capped_load b h Q R z bp hd pr dis clean cost).1
    rw [eq] at val
    refine le_trans (add_le_add le_rfl ?_) val
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro p pq _
    split_ifs
    · exact (cost p pq).1
    · exact le_rfl

/-- §3, the discarded external-square rows in the canonical source. -/
theorem slow_external_square_count (U M : ℕ) (up : 0 < U) :
    (((window 0 M).filter (fun a => ∃ p ∈ primesTo M, U < p ∧ p^2 ∣ a)).card:ℝ)
      ≤ (M:ℝ)/U := by
  classical
  let D := fun i : ℕ => (window 0 M).filter (fun a => (U+i+1)^2 ∣ a)
  have sub : (window 0 M).filter (fun a => ∃ p ∈ primesTo M, U < p ∧ p^2 ∣ a) ⊆
      (range M).biUnion D := by
    intro a ha
    obtain ⟨aw,p,pm,pu,pd⟩ := mem_filter.mp ha
    have le := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp pm).1)
    refine mem_biUnion.mpr ⟨p-U-1,mem_range.mpr (by omega),mem_filter.mpr ⟨aw,?_⟩⟩
    rwa [show U+(p-U-1)+1 = p by omega]
  let f := fun i : ℕ => (M:ℝ)/↑(U+i)
  have bound (i : ℕ) : ((D i).card:ℝ) ≤ f i - f (i+1) := by
    have pos : 0 < U+i+1 := by omega
    have c : (D i).card = M/(U+i+1)^2 := by
      change countLevel (window 0 M) ((U+i+1)^2) = _
      rw [countLevel_window _ _ _ (pow_pos pos 2)]
      simp
    rw [c]
    have h : (0:ℝ) < ↑(U+i) := by exact_mod_cast (show 0 < U+i by omega)
    have b : ((M/(U+i+1)^2:ℕ):ℝ) ≤ (M:ℝ)/↑((U+i+1)^2 : ℕ) := by
      have den : (0:ℝ) < ↑((U+i+1)^2 : ℕ) := by exact_mod_cast pow_pos pos 2
      apply (le_div_iff₀ den).mpr
      exact_mod_cast Nat.div_mul_le_self M ((U+i+1)^2)
    refine b.trans ?_
    dsimp only [f]
    rw [← Nat.add_assoc U i 1, Nat.cast_pow, Nat.cast_add (U+i) 1, Nat.cast_one]
    have g : (0:ℝ) < ↑(U+i)+1 := by linarith
    rw [div_le_iff₀ (pow_pos g 2), sub_mul, sq,
      ← mul_assoc ((M:ℝ)/(↑(U+i)+1)), div_mul_cancel₀ _ g.ne',
      div_mul_eq_mul_div, le_sub_iff_add_le, le_div_iff₀ h]
    linarith only [Nat.cast_nonneg (α:=ℝ) M]
  calc
    _ ≤ (((range M).biUnion D).card:ℝ) := Nat.cast_le.mpr (card_le_card sub)
    _ ≤ ∑ i ∈ range M, ((D i).card:ℝ) := by
      exact_mod_cast (card_biUnion_le : ((range M).biUnion D).card ≤ ∑ i ∈ range M, (D i).card)
    _ ≤ ∑ i ∈ range M, (f i - f (i+1)) := sum_le_sum (fun i _ => bound i)
    _ = f 0 - f M := by
      rw [sum_sub_distrib]
      have e := Finset.sum_range_sub f M
      rw [sum_sub_distrib] at e
      linarith
    _ ≤ (M:ℝ)/U := by
      have fm : 0 ≤ f M := by dsimp [f]; positivity
      simpa [f] using sub_le_self (f 0) fm

/-- §3, full price lost on the external-square exception, by subset entropy. -/
theorem slow_external_square_price (M U r : ℕ) (A P : Finset ℕ) (w : ℕ → ℕ → ℝ)
    (up : 0 < U) (mp : 0 < M) (primes : ∀ p ∈ P, p.Prime)
    (size : P.card ≤ M) (zero : ∀ p ∈ P, w p 0 = 0)
    (mono : ∀ p ∈ P, Monotone (w p)) (cap : ∀ p ∈ P, ∀ j, w p j ≤ 1)
    (bank : A ⊆ window 0 M) (half : 2*A.card ≤ M)
    (good : 0 ≤ objective A (window r M) (cappedLoad P w)) :
    (∑ a ∈ A.filter (fun a => ∃ p ∈ primesTo M, U < p ∧ p^2 ∣ a), cappedLoad P w a) ≤
      (M:ℝ)/U * (Real.exp 1*8 + Real.log U + 1) := by
  let C := A.filter (fun a => ∃ p ∈ primesTo M, U < p ∧ p^2 ∣ a)
  have ur : (0:ℝ) < U := by exact_mod_cast up
  have mr : (0:ℝ) < M := by exact_mod_cast mp
  have lu : 0 ≤ Real.log U := Real.log_nonneg (by exact_mod_cast up)
  have cb : (C.card:ℝ) ≤ (M:ℝ)/U := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (slow_external_square_count U M up)
    intro a ha
    exact mem_filter.mpr ⟨bank (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  change (∑ a ∈ C, cappedLoad P w a) ≤ _
  rcases C.eq_empty_or_nonempty with ce|cn
  · rw [ce,sum_empty]
    positivity
  have ent := (capped_mean_and_entropy M M r A P w mp le_rfl primes size zero mono
    cap bank half good).2 C ((filter_subset _ _).trans bank) cn
  have cr : (0:ℝ) < C.card := by exact_mod_cast card_pos.mpr cn
  have err := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (div_pos (div_pos mr ur) cr)) cr.le
  rw [sub_mul, div_mul_cancel₀ _ cr.ne'] at err
  have eq : Real.log (Real.exp (Real.exp 1*8)*M/C.card) =
      Real.exp 1*8 + Real.log U + Real.log ((M:ℝ)/U/C.card) := by
    rw [Real.log_div (by positivity) cr.ne', Real.log_mul (Real.exp_pos _).ne' mr.ne',
      Real.log_exp, Real.log_div (by positivity) cr.ne', Real.log_div mr.ne' ur.ne']
    ring
  rw [eq] at ent
  have cost := mul_le_mul_of_nonneg_right cb (show 0 ≤ Real.exp 1*8 + Real.log U by positivity)
  linarith only [ent,err,cost,cr]

/-- §3, full capped price of the smooth-part exception. -/
theorem slow_large_smooth_price (M U r : ℕ) (A P : Finset ℕ) (w : ℕ → ℕ → ℝ)
    (up : 0 < U) (mp : 0 < M) (vl : 20 ≤ Real.log U)
    (primes : ∀ p ∈ P, p.Prime) (size : P.card ≤ M)
    (zero : ∀ p ∈ P, w p 0 = 0) (mono : ∀ p ∈ P, Monotone (w p))
    (cap : ∀ p ∈ P, ∀ j, w p j ≤ 1) (bank : A ⊆ window 0 M)
    (half : 2*A.card ≤ M) (good : 0 ≤ objective A (window r M) (cappedLoad P w)) :
    let h := fun b : ℕ => ∏ p ∈ primesTo U, p^b.factorization p
    let L := Real.log M/(2*Real.log U)
    (∑ a ∈ A.filter (fun b => M < (h b)^2), cappedLoad P w a) ≤
      (M:ℝ)*Real.exp (8*Real.exp 1-L)*(L+1) := by
  intro h L
  let C := A.filter (fun b => M < (h b)^2)
  let Y := (M:ℝ)*Real.exp (8*Real.exp 1-L)
  have mr : (0:ℝ) < M := by exact_mod_cast mp
  have yp : 0 < Y := mul_pos mr (Real.exp_pos _)
  have lp : 0 ≤ L := div_nonneg (Real.log_nonneg (by exact_mod_cast mp)) (by linarith)
  have cb : (C.card:ℝ) ≤ Y := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (slow_large_smooth_count U M mp up vl)
    intro a ha
    exact mem_filter.mpr ⟨bank (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  change (∑ a ∈ C, cappedLoad P w a) ≤ Y*(L+1)
  rcases C.eq_empty_or_nonempty with ce|cn
  · rw [ce,sum_empty]
    positivity
  have ent := (capped_mean_and_entropy M M r A P w mp le_rfl primes size zero mono
    cap bank half good).2 C ((filter_subset _ _).trans bank) cn
  have cr : (0:ℝ) < C.card := by exact_mod_cast card_pos.mpr cn
  have err := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (div_pos yp cr)) cr.le
  rw [sub_mul, div_mul_cancel₀ _ cr.ne'] at err
  have eq : Real.log (Real.exp (Real.exp 1*8)*M/C.card) = L + Real.log (Y/C.card) := by
    rw [Real.log_div (by positivity) cr.ne', Real.log_mul (Real.exp_pos _).ne' mr.ne',
      Real.log_exp, Real.log_div yp.ne' cr.ne']
    dsimp only [Y]
    rw [Real.log_mul mr.ne' (Real.exp_pos _).ne',Real.log_exp]
    ring
  rw [eq] at ent
  linarith only [ent,err,mul_le_mul_of_nonneg_right cb lp,cr]

/-- §6, construct the prime intervals after fixing the complementary product.
Here exp (2*w) is the common lower cutoff for the largest prime. -/
theorem slow_ordered_prime_intervals (P : Finset ℕ) (V : Finset (Finset ℕ))
    (u T w : ℝ) (up : 0 < u) (ut : u ≤ T) (wl : 3 ≤ w)
    (pr : ∀ p ∈ P, p.Prime) (sub : ∀ D ∈ V, D ⊆ P)
    (ne : ∀ D ∈ V, D.Nonempty)
    (bounds : ∀ D ∈ V, u ≤ ((D.prod id:ℕ):ℝ) ∧ ((D.prod id:ℕ):ℝ) ≤ T)
    (large : ∀ D ∈ V, ∀ h : D.Nonempty, Real.exp (2*w) ≤ (D.max' h:ℝ)) :
    (∑ D ∈ V, 1/((D.prod id : ℕ):ℝ)) ≤
      (14/w*(1+Real.log (T/u)))*Real.exp (∑ p ∈ P, 1/(p:ℝ)) := by
  let f := fun E : Finset ℕ => ((E.prod id:ℕ):ℝ)
  let X := fun E => max (Real.exp (2*w)) (u/f E)
  let L := fun E => ⌊X E / 2⌋₊
  let M := fun E => max (L E) ⌊T/f E⌋₊
  have ew : 4 ≤ Real.exp w := by linarith [Real.add_one_le_exp w]
  have low (E : Finset ℕ) : Real.exp w ≤ (L E:ℝ) ∧ X E ≤ 4*(L E:ℝ) := by
    have a : Real.exp (2*w) ≤ X E := le_max_left _ _
    rw [two_mul,Real.exp_add] at a
    have b : X E/2 < (L E:ℝ)+1 := Nat.lt_floor_add_one _
    constructor <;> nlinarith
  have fp (E : Finset ℕ) (he : E ∈ P.powerset) : 0 < f E := by
    have pos : 0 < E.prod id := prod_pos (fun p pq => (pr p (mem_powerset.mp he pq)).pos)
    dsimp only [f]
    exact_mod_cast pos
  have wp : 0 < w := by linarith
  have one : 1 ≤ T/u := (one_le_div up).mpr ut
  have lr := Real.log_nonneg one
  refine slow_ordered_reciprocal_complements P V L M _ (by positivity) pr sub ne ?_
    (fun E _ => le_max_left _ _) ?_ ?_
  · intro E _
    have a : (2:ℝ) ≤ L E := by linarith [(low E).1]
    exact_mod_cast a
  · intro D hd h
    let p := D.max' h
    let E := D.erase p
    have fe := fp E (mem_powerset.mpr ((erase_subset p D).trans (sub D hd)))
    have eq : f E * (p:ℝ) = ((D.prod id:ℕ):ℝ) := by
      have e : E.prod id * p = D.prod id := by
        simpa only [id_eq] using prod_erase_mul D id (max'_mem D h)
      dsimp only [f]
      exact_mod_cast e
    have lo : X E ≤ (p:ℝ) := by
      apply max_le (large D hd h)
      rw [div_le_iff₀ fe,mul_comm,eq]
      exact (bounds D hd).1
    have po : 0 < (p:ℝ) := (Real.exp_pos _).trans_le (large D hd h)
    change L E < p ∧ p ≤ M E
    constructor
    · have a : (L E:ℝ) ≤ X E/2 := Nat.floor_le
        (div_nonneg ((Real.exp_pos _).le.trans (le_max_left _ _)) (by norm_num))
      have b : (L E:ℝ) < p := by linarith
      exact_mod_cast b
    · refine le_trans ?_ (show ⌊T/f E⌋₊ ≤ M E from le_max_right _ _)
      apply Nat.le_floor
      rw [le_div_iff₀ fe,mul_comm,eq]
      exact (bounds D hd).2
  · intro E he
    have fe := fp E he
    have lp := (Real.exp_pos _).trans_le (low E).1
    have ll := (Real.le_log_iff_exp_le lp).mpr (low E).1
    have ratio : (M E:ℝ) ≤ 4*(T/u)*(L E:ℝ) := by
      have a : u/f E ≤ 4*(L E:ℝ) := le_trans (le_max_right _ _) (low E).2
      have b := mul_le_mul_of_nonneg_left a (show 0 ≤ T/u by linarith)
      have e : T/u*(u/f E) = T/f E := by field_simp <;> ring
      rw [e] at b
      dsimp only [M]
      rw [Nat.cast_max]
      apply max_le
      · nlinarith
      · exact le_trans (Nat.floor_le (div_nonneg (up.le.trans ut) fe.le)) (by linarith)
    have mp : 0 < (M E:ℝ) := lp.trans_le (Nat.cast_le.mpr (le_max_left _ _))
    have tl : 0 < T/u := by linarith
    have a := Real.log_le_log mp ratio
    rw [Real.log_mul (by positivity) lp.ne',Real.log_mul (by norm_num) tl.ne'] at a
    have c := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
    apply (div_le_iff₀ (wp.trans_le ll)).mpr
    have e : 14/w*(1+Real.log (T/u))*w = 14*(1+Real.log (T/u)) := by field_simp
    have b := mul_le_mul_of_nonneg_left ll (show 0 ≤ 14/w*(1+Real.log (T/u)) by positivity)
    linarith

/-- §6, the largest prime cutoff forced by short pairs of rank at most r. -/
theorem slow_ranked_reciprocal_interval (P : Finset ℕ) (V : Finset (Finset ℕ))
    (u T L r : ℝ) (up : 0 < u) (ut : u ≤ T) (rp : 0 < r)
    (room : 3 ≤ L/(26*r)) (pr : ∀ p ∈ P, p.Prime)
    (sub : ∀ D ∈ V, D ⊆ P) (ne : ∀ D ∈ V, D.Nonempty)
    (bounds : ∀ D ∈ V, u ≤ ((D.prod id:ℕ):ℝ) ∧ ((D.prod id:ℕ):ℝ) ≤ T)
    (rank : ∀ D ∈ V, (D.card:ℝ) ≤ r)
    (large : ∀ D ∈ V, Real.exp (L/13) ≤ ((D.prod id:ℕ):ℝ)) :
    (∑ D ∈ V, 1/((D.prod id : ℕ):ℝ)) ≤
      (14/(L/(26*r))*(1+Real.log (T/u)))*Real.exp (∑ p ∈ P, 1/(p:ℝ)) := by
  refine slow_ordered_prime_intervals P V u T _ up ut room pr sub ne bounds ?_
  intro D hd h
  let p := D.max' h
  have po : (1:ℝ) ≤ p := by exact_mod_cast (pr p (sub D hd (max'_mem D h))).pos
  have pos : (0:ℝ) < p := by linarith
  have le : ((D.prod id:ℕ):ℝ) ≤ (p:ℝ)^D.card := by
    rw [Nat.cast_prod, ← prod_const]
    apply Finset.prod_le_prod
    · intro q _; exact Nat.cast_nonneg _
    · intro q hq; exact Nat.cast_le.mpr (le_max' D q hq)
  have a := (Real.le_log_iff_exp_le (pow_pos pos D.card)).mpr ((large D hd).trans le)
  rw [Real.log_pow] at a
  apply (Real.le_log_iff_exp_le pos).mp
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [a,mul_le_mul_of_nonneg_right (rank D hd) (Real.log_nonneg po)]

/-- §6, sum the short quotient windows over the ordered pairs u ≤ v.
Each v has an actual squarefree representation by its significant factors. -/
theorem slow_ordered_quotient_windows (P U : Finset ℕ) (V : ℕ → Finset ℕ)
    (T W L r : ℝ) (z : ℕ → ℕ → ℝ)
    (wp : 2 ≤ W) (rp : 0 < r) (room : 3 ≤ L/(26*r))
    (pr : ∀ p ∈ P, p.Prime)
    (us : ∀ u ∈ U, 0 < u ∧ (u:ℝ) ≤ T)
    (ord : ∀ u ∈ U, ∀ v ∈ V u, u ≤ v ∧ (v:ℝ) ≤ T)
    (large : ∀ u ∈ U, ∀ v ∈ V u, Real.exp (L/13) ≤ (v:ℝ))
    (fac : ∀ u ∈ U, ∀ v ∈ V u,
      ∃ D : Finset ℕ, D ⊆ P ∧ D.Nonempty ∧ (D.card:ℝ) ≤ r ∧ D.prod id = v)
    (zp : ∀ u ∈ U, ∀ v ∈ V u, 0 ≤ z u v)
    (short : ∀ u ∈ U, ∀ v ∈ V u, T^2/u/v ≤ W) :
    let H := fun u v : ℕ => T^2/u/v
    let K := 14/(L/(26*r))*Real.exp (∑ p ∈ P, 1/(p:ℝ))
    (∑ u ∈ U, ∑ v ∈ V u,
      ((siftRows (Ioc ⌊z u v⌋₊ ⌊z u v + H u v⌋₊) (primesTo ⌊W⌋₊)).card:ℝ)) ≤
      (∑ u ∈ U, 144*(T^2/u)) * (K * (1 + 1/Real.log 2)) := by
  intro H K
  have lp : 0 < L/(26*r) := by linarith
  have up (u : ℕ) (hu : u ∈ U) : (0:ℝ) < u := by exact_mod_cast (us u hu).1
  have ratio (u : ℕ) (hu : u ∈ U) : 1 ≤ T/u :=
    (one_le_div (up u hu)).mpr (us u hu).2
  have len (u : ℕ) (hu : u ∈ U) (v : ℕ) (hv : v ∈ V u) : T/u ≤ H u v := by
    have vp : (0:ℝ) < v := by exact_mod_cast (us u hu).1.trans_le (ord u hu v hv).1
    have tp := (up u hu).trans_le (us u hu).2
    dsimp only [H]
    rw [le_div_iff₀ vp,div_mul_eq_mul_div,div_le_div_iff_of_pos_right (up u hu),sq]
    exact mul_le_mul_of_nonneg_left (ord u hu v hv).2 tp.le
  refine slow_ordered_short_intersections U V H
    (fun u v => ((siftRows (Ioc ⌊z u v⌋₊ ⌊z u v + H u v⌋₊) (primesTo ⌊W⌋₊)).card:ℝ))
    (fun u => 144*(T^2/u)) (fun u => T/u) K (by dsimp [K]; positivity)
    (by intros; positivity) ratio len ?_ ?_
  · intro u hu v hv
    have a := slow_sieve_short_upper W (z u v) (H u v) wp (zp u hu v hv)
      ((ratio u hu).trans (len u hu v hv))
    rw [min_eq_right (show H u v ≤ W from short u hu v hv)] at a
    refine a.trans (le_of_eq ?_)
    dsimp only [H]
    ring
  · intro u hu
    classical
    let D := fun v : ℕ => if hv : v ∈ V u then (fac u hu v hv).choose else ∅
    have spec (v : ℕ) (hv : v ∈ V u) :
        D v ⊆ P ∧ (D v).Nonempty ∧ ((D v).card:ℝ) ≤ r ∧ (D v).prod id = v := by
      simpa only [D,dif_pos hv] using (fac u hu v hv).choose_spec
    have eq (v : ℕ) (hv : v ∈ V u) := (spec v hv).2.2.2
    have inj : Set.InjOn D (↑(V u) : Set ℕ) := by
      intro a ha b hb e
      exact (eq a ha).symm.trans ((congrArg (fun E : Finset ℕ => E.prod id) e).trans (eq b hb))
    have bd := slow_ranked_reciprocal_interval P ((V u).image D) u T L r
      (up u hu) (us u hu).2 rp room pr
      (by intro E he; obtain ⟨v,hv,rfl⟩ := mem_image.mp he; exact (spec v hv).1)
      (by intro E he; obtain ⟨v,hv,rfl⟩ := mem_image.mp he; exact (spec v hv).2.1)
      (by
        intro E he
        obtain ⟨v,hv,rfl⟩ := mem_image.mp he
        rw [eq v hv]
        exact ⟨Nat.cast_le.mpr (ord u hu v hv).1,(ord u hu v hv).2⟩)
      (by intro E he; obtain ⟨v,hv,rfl⟩ := mem_image.mp he; exact (spec v hv).2.2.1)
      (by
        intro E he
        obtain ⟨v,hv,rfl⟩ := mem_image.mp he
        rw [eq v hv]
        exact large u hu v hv)
    rw [sum_image inj] at bd
    refine le_trans (le_of_eq ?_) (bd.trans (le_of_eq ?_))
    · exact sum_congr rfl (fun v hv => by rw [eq v hv])
    · dsimp [K]; ring

/-- §4, ordered distinct-prime counts on an arbitrary target window.
Each tuple contributes the canonical floor count or one more. -/
theorem slow_shifted_factorial_bounds (s M d k : ℕ) (Q : Finset ℕ)
    (dp : 0 < d) (pr : ∀ p ∈ Q, p.Prime) (cd : ∀ p ∈ Q, d.Coprime p) :
    let F := fun r : ℕ => ∑ b ∈ window r M, if d ∣ b then falling k (saturationLoad Q b) else 0
    F 0 ≤ F s ∧ F s ≤ F 0 + (Q.card:ℝ)^k := by
  let G := fun (r d k : ℕ) (Q : Finset ℕ) =>
    ∑ b ∈ window r M, if d ∣ b then falling k (saturationLoad Q b) else 0
  have step (r d k : ℕ) (Q : Finset ℕ) (cd : ∀ p ∈ Q, d.Coprime p) :
      G r d (k+1) Q = ∑ p ∈ Q, G r (d*p) k (Q.erase p) := by
    have expand (b : ℕ) :
        (if d ∣ b then falling (k+1) (saturationLoad Q b) else 0) =
        ∑ q ∈ Q, if d*q ∣ b then falling k (saturationLoad (Q.erase q) b) else 0 := by
      rw [falling]
      by_cases h : d ∣ b
      · rw [if_pos h]
        conv_lhs => lhs; unfold saturationLoad
        rw [sum_mul]
        refine sum_congr rfl fun q hq => ?_
        by_cases qb : q ∣ b
        · have eq : saturationLoad Q b = 1 + saturationLoad (Q.erase q) b := by
            unfold saturationLoad
            rw [← add_sum_erase Q _ hq,if_pos qb]
          rw [if_pos qb,if_pos ((cd q hq).mul_dvd_of_dvd_of_dvd h qb),one_mul,eq,add_sub_cancel_left]
        · have no : ¬d*q ∣ b := fun dv => qb ((dvd_mul_left q d).trans dv)
          rw [if_neg qb,if_neg no,zero_mul]
      · rw [if_neg h]
        exact (sum_eq_zero fun q _ => if_neg fun dv => h ((dvd_mul_right d q).trans dv)).symm
    dsimp only [G]
    simp_rw [expand]
    rw [sum_comm]
  change G 0 d k Q ≤ G s d k Q ∧ G s d k Q ≤ G 0 d k Q + (Q.card:ℝ)^k
  induction k generalizing d Q with
  | zero =>
    have c := countLevel_window_error s M d dp
    have e : countLevel (window 0 M) d = M/d := by rw [countLevel_window _ _ _ dp]; simp
    simp only [G,falling,pow_zero,sum_boole]
    change (countLevel (window 0 M) d:ℝ) ≤ countLevel (window s M) d ∧
      (countLevel (window s M) d:ℝ) ≤ (countLevel (window 0 M) d:ℝ)+1
    rw [e]
    exact_mod_cast c
  | succ k ih =>
    rw [step 0 d k Q cd,step s d k Q cd]
    have pair (p : ℕ) (hp : p ∈ Q) :
        G 0 (d*p) k (Q.erase p) ≤ G s (d*p) k (Q.erase p) ∧
        G s (d*p) k (Q.erase p) ≤ G 0 (d*p) k (Q.erase p) + (Q.card:ℝ)^k := by
      have sub := erase_subset p Q
      have a := ih (d*p) (Q.erase p) (Nat.mul_pos dp (pr p hp).pos)
        (fun q hq => pr q (sub hq)) (by
          intro q hq
          exact Nat.coprime_mul_iff_left.mpr ⟨cd q (sub hq),
            (Nat.coprime_primes (pr p hp) (pr q (sub hq))).mpr (mem_erase.mp hq).1.symm⟩)
      exact ⟨a.1,a.2.trans (add_le_add le_rfl (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (card_le_card sub)) _))⟩
    refine ⟨sum_le_sum (fun p hp => (pair p hp).1),?_⟩
    have a := sum_le_sum (fun p hp => (pair p hp).2)
    rwa [sum_add_distrib,sum_const,nsmul_eq_mul,← pow_succ'] at a

/-- §4, the small significant pool forces target hinge mass at exact rank k.
The lower bound retains both floor errors and the repeated-choice loss. -/
theorem slow_small_pool_hinge (s M k : ℕ) (Q P : Finset ℕ) (z : ℕ → ℝ)
    (κ r δ : ℝ) (mp : 0 < M) (pr : ∀ p ∈ Q, p.Prime) (sub : Q ⊆ P)
    (price : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) (sig : ∀ p ∈ Q, κ ≤ z p)
    (high : 2 ≤ (k:ℝ)*κ) (rp : 0 ≤ r) (del : 0 ≤ δ)
    (atom : ∀ p ∈ Q, (1:ℝ)/p ≤ δ) (room : r+k*δ ≤ reciprocalMass Q) :
    let Z := fun b : ℕ => ∑ p ∈ P, min (z p * (b.factorization p:ℝ)) 1
    (M:ℝ)*(r^k-(reciprocalMass Q)^(k+1)) - (Q.card:ℝ)^k - (Q.card:ℝ)^(k+1) ≤
      (k.factorial:ℝ)*(∑ b ∈ window s M, max (Z b-1) 0) := by
  intro Z
  have point (j n : ℕ) : falling j (n:ℝ) - falling (j+1) (n:ℝ) ≤
      if n = j then (j.factorial:ℝ) else 0 := by
    induction j generalizing n with
    | zero =>
      cases n with
      | zero => simp [falling]
      | succ n => simp [falling] <;> linarith [Nat.cast_nonneg (α:=ℝ) n]
    | succ j ih =>
      cases n with
      | zero => simp [falling]
      | succ n =>
        change ((n+1:ℕ):ℝ)*falling j (((n+1:ℕ):ℝ)-1) -
          ((n+1:ℕ):ℝ)*falling (j+1) (((n+1:ℕ):ℝ)-1) ≤ _
        rw [Nat.cast_succ,add_sub_cancel_right,← mul_sub]
        have a := mul_le_mul_of_nonneg_left (ih n) (show (0:ℝ) ≤ n+1 by positivity)
        by_cases e : n = j
        · subst n
          simpa [Nat.factorial_succ] using a
        · simpa [e] using a
  have pay (b : ℕ) (hb : b ∈ window s M) :
      falling k (saturationLoad Q b) - falling (k+1) (saturationLoad Q b) ≤
        (k.factorial:ℝ)*max (Z b-1) 0 := by
    have bp : 0 < b := lt_of_le_of_lt (Nat.zero_le s) (mem_Ioc.mp hb).1
    let T := Q.filter (· ∣ b)
    have eq : saturationLoad Q b = (T.card:ℝ) := by simp [T,saturationLoad,sum_boole]
    rw [eq]
    refine (point k T.card).trans ?_
    split_ifs with e
    · have lo : (T.card:ℝ)*κ ≤ Z b := by
        calc
          _ = ∑ _p ∈ T, κ := by simp
          _ ≤ ∑ p ∈ T, min (z p * (b.factorization p:ℝ)) 1 := by
            apply sum_le_sum
            intro p pt
            obtain ⟨pq,pd⟩ := mem_filter.mp pt
            have v : 1 ≤ b.factorization p :=
              ((pr p pq).pow_dvd_iff_le_factorization bp.ne').mp (by simpa using pd)
            obtain ⟨zp,zu⟩ := price p (sub pq)
            exact (sig p pq).trans (le_min
              (le_mul_of_one_le_right zp (by exact_mod_cast v)) zu)
          _ ≤ Z b := by
            apply sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans sub)
            intro p ph _
            exact le_min (mul_nonneg (price p ph).1 (Nat.cast_nonneg _)) zero_le_one
      rw [e] at lo
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (le_max_of_le_left (by linarith))
    · exact mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
  let F := fun (a j : ℕ) => ∑ b ∈ window a M, falling j (saturationLoad Q b)
  have shift (j : ℕ) : F 0 j ≤ F s j ∧ F s j ≤ F 0 j + (Q.card:ℝ)^j := by
    simpa [F] using slow_shifted_factorial_bounds s M 1 j Q one_pos pr
      (fun p _ => Nat.coprime_one_left p)
  have cop : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → p.Coprime q :=
    fun p hp q hq => (Nat.coprime_primes (pr p hp) (pr q hq)).mpr
  have low := (factorial_average_bounds M 1 Q k mp one_pos (fun p hp => (pr p hp).pos)
    cop (fun p _ => Nat.coprime_one_left p) r δ rp del atom (Or.inr room)).1
  have hi := (factorial_average_bounds M 1 Q (k+1) mp one_pos (fun p hp => (pr p hp).pos)
    cop (fun p _ => Nat.coprime_one_left p) 0 δ le_rfl del atom (Or.inl rfl)).2
  have mr : (0:ℝ) < M := by exact_mod_cast mp
  have l : r^k - (Q.card:ℝ)^k/M ≤ F 0 k/M := by simpa [factorialAverage,F] using low
  have u : F 0 (k+1)/M ≤ (reciprocalMass Q)^(k+1) := by simpa [factorialAverage,F] using hi
  have a := (le_div_iff₀ mr).mp l
  rw [sub_mul,div_mul_cancel₀ _ mr.ne'] at a
  have tot := sum_le_sum pay
  rw [sum_sub_distrib,← mul_sum] at tot
  change F s k - F s (k+1) ≤ _ at tot
  linarith only [a,(div_le_iff₀ mr).mp u,(shift k).1,(shift (k+1)).2,tot]

/-- §4. Stop a price band at its first reciprocal-mass crossing.
Every unselected prime is larger than every member of the pool. -/
theorem slow_initial_prime_pool (P : Finset ℕ) (X t : ℝ)
    (xp : 0 < X) (tp : 0 < t) (above : ∀ p ∈ P, X < (p:ℝ)) :
    ∃ Q : Finset ℕ, Q ⊆ P ∧ reciprocalMass Q ≤ t + 1/X ∧
      (t ≤ reciprocalMass P → t ≤ reciprocalMass Q) ∧
      (∀ p ∈ P, p ∉ Q → t ≤ reciprocalMass Q ∧ ∀ q ∈ Q, q < p) := by
  classical
  by_cases hit : t ≤ reciprocalMass P
  · have ne : P.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h] at hit
      simp [reciprocalMass] at hit
      exact (not_le_of_gt tp) hit
    let B := fun n : ℕ => P.filter (fun p => p ≤ n)
    have ex : ∃ n : ℕ, t ≤ reciprocalMass (B n) := by
      refine ⟨P.max' ne,?_⟩
      have eq : B (P.max' ne) = P := by
        ext p
        exact ⟨fun h => (mem_filter.mp h).1,fun hp => mem_filter.mpr ⟨hp,le_max' P p hp⟩⟩
      rwa [eq]
    let n := Nat.find ex
    have crosses : t ≤ reciprocalMass (B n) := Nat.find_spec ex
    let A := P.filter (fun p => p < n)
    have below : reciprocalMass A < t := by
      by_cases nz : n = 0
      · have ae : A = ∅ := by ext p; simp [A,nz]
        rw [ae]; simpa [reciprocalMass] using tp
      have eq : B (n-1) = A := by
        ext p
        simp only [A,B,mem_filter]
        exact and_congr_right (fun _ => by omega)
      by_contra! h
      have impossible : n ≤ n-1 := Nat.find_min' ex (show t ≤ reciprocalMass (B (n-1)) by rwa [eq])
      omega
    refine ⟨B n, filter_subset _ _, ?_, fun _ => crosses, ?_⟩
    · by_cases hn : n ∈ P
      · have eq : B n = insert n A := by
          ext p
          simp only [B,A,mem_filter,mem_insert]
          constructor
          · rintro ⟨hp,le⟩
            rcases lt_or_eq_of_le le with lt|eq
            · exact Or.inr ⟨hp,lt⟩
            · exact Or.inl eq
          · rintro (rfl|⟨hp,lt⟩)
            · exact ⟨hn,le_rfl⟩
            · exact ⟨hp,lt.le⟩
        have no : n ∉ A := by simp [A]
        have e : reciprocalMass (B n) = 1/(n:ℝ) + reciprocalMass A := by
          simp only [eq,reciprocalMass,sum_insert no]
        rw [e,add_comm (1/(n:ℝ))]
        exact add_le_add below.le (one_div_le_one_div_of_le xp (above n hn).le)
      · have eq : B n = A := by
          ext p
          simp only [B,A,mem_filter]
          constructor
          · rintro ⟨hp,le⟩
            exact ⟨hp,lt_of_le_of_ne le (fun e => hn (e ▸ hp))⟩
          · exact fun h => ⟨h.1,h.2.le⟩
        rw [eq]
        exact below.le.trans (le_add_of_nonneg_right (by positivity))
    · intro p hp out
      have np : n < p := lt_of_not_ge (fun le => out (mem_filter.mpr ⟨hp,le⟩))
      exact ⟨crosses,fun q hq => lt_of_le_of_lt (mem_filter.mp hq).2 np⟩
  · exact ⟨P,(fun _ hp => hp),(le_of_not_ge hit).trans (le_add_of_nonneg_right (by positivity)),
      fun h => h,fun p hp out => (out hp).elim⟩

/-- §4. If the small significant part reaches the proposed mass t, the
actual target penalty forces this numerical inequality. The source bank
is the full A, without a separate assumption on the target penalty. -/
theorem slow_small_pool_entropy (s M k : ℕ) (A : Finset ℕ) (z : ℕ → ℝ)
    (U P₀ κ t : ℝ) (mp : 0 < M) (up : 0 < U) (p0 : 0 ≤ P₀) (tp : 0 < t)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1)
    (bank : A ⊆ window 0 M) (half : 2*A.card ≤ M) (ne : A.Nonempty)
    (high : 2 ≤ (k:ℝ)*κ) (room : (k:ℝ)*(1/U) ≤ t)
    (good : 0 ≤ objective A (window s M) (cappedLoad (primesTo M)
      (fun p j => min (z p * (j:ℝ)) 1)))
    (hit : t ≤ reciprocalMass ((primesTo M).filter
      (fun p : ℕ => U < (p:ℝ) ∧ (p:ℝ) ≤ P₀ ∧ κ < z p))) :
    (M:ℝ)*((t-k*(1/U))^k - (t+1/U)^(k+1)) - P₀^k - P₀^(k+1) ≤
      (k.factorial:ℝ)*((A.card:ℝ)*(Real.exp 1*8+Real.log ((M:ℝ)/A.card))) := by
  let S := (primesTo M).filter (fun p : ℕ => U < (p:ℝ) ∧ (p:ℝ) ≤ P₀ ∧ κ < z p)
  obtain ⟨Q,sub,upper,lower,_⟩ := slow_initial_prime_pool S U t up tp
    (fun p hp => (mem_filter.mp hp).2.1)
  have incl : Q ⊆ primesTo M := sub.trans (filter_subset _ _)
  have pr : ∀ p ∈ primesTo M, p.Prime := fun p hp => (mem_filter.mp hp).2
  have card : (Q.card:ℝ) ≤ P₀ := by
    have inc : Q ⊆ Icc 1 ⌊P₀⌋₊ := by
      intro p hp
      exact mem_Icc.mpr ⟨(pr p (incl hp)).pos,Nat.le_floor (mem_filter.mp (sub hp)).2.2.1⟩
    have c := card_le_card inc
    simp at c
    exact (Nat.cast_le.mpr c).trans (Nat.floor_le p0)
  have step := slow_small_pool_hinge s M k Q (primesTo M) z κ (t-k*(1/U)) (1/U)
    mp (fun p hp => pr p (incl hp)) incl price
    (fun p hp => (mem_filter.mp (sub hp)).2.2.2.le) high (sub_nonneg.mpr room)
    (by positivity) (fun p hp => one_div_le_one_div_of_le up (mem_filter.mp (sub hp)).2.1.le)
    (by rw [sub_add_cancel]; exact lower hit)
  dsimp only at step
  have size : (primesTo M).card ≤ M := by
    have inc : primesTo M ⊆ Icc 1 M := by
      intro p hp
      exact mem_Icc.mpr ⟨(pr p hp).pos,Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)⟩
    simpa using card_le_card inc
  have ent := slow_entropy_penalty_budget M M s A (primesTo M)
    (fun p j => min (z p * (j:ℝ)) 1) mp le_rfl pr size (by intro p _; simp)
    (by
      intro p hp i j ij
      exact min_le_min (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ij) (price p hp).1) le_rfl)
    (fun _ _ _ => min_le_right _ _) bank half ne good
  have mass : 0 ≤ reciprocalMass Q := sum_nonneg (fun _ _ => by positivity)
  have loss := pow_le_pow_left₀ mass upper (k+1)
  refine le_trans ?_ (step.trans (mul_le_mul_of_nonneg_left ent (Nat.cast_nonneg _)))
  exact sub_le_sub (sub_le_sub
    (mul_le_mul_of_nonneg_left (sub_le_sub_left loss _) (Nat.cast_nonneg _))
    (pow_le_pow_left₀ (Nat.cast_nonneg _) card k))
    (pow_le_pow_left₀ (Nat.cast_nonneg _) card (k+1))

theorem slow_rare_regular_split (S : Finset ℕ) (z : ℕ → ℝ) (P₀ lam w : ℝ)
    (pp : 0 < P₀) (lp : 0 < lam) (wp : 0 < w)
    (price : ∀ p ∈ S, 0 ≤ z p ∧ z p ≤ 1) :
    ∃ E : Finset ℕ, E ⊆ S ∧
      reciprocalMass E ≤ reciprocalMass (S.filter (fun p => (p:ℝ) ≤ P₀)) +
        (⌊1/w⌋₊+1 : ℕ) * (lam+1/P₀) ∧
      ∀ p ∈ S \ E, P₀ < (p:ℝ) ∧ ∃ Q : Finset ℕ, Q ⊆ E ∧
        lam ≤ reciprocalMass Q ∧ reciprocalMass Q ≤ lam+1/P₀ ∧
        ∀ q ∈ Q, P₀ < (q:ℝ) ∧ q < p ∧ |z q-z p| ≤ w := by
  classical
  let i := fun p : ℕ => ⌊z p / w⌋₊
  let I := range (⌊1/w⌋₊+1)
  let A := S.filter (fun p : ℕ => (p:ℝ) ≤ P₀)
  let B := fun j : ℕ => S.filter (fun p : ℕ => P₀ < (p:ℝ) ∧ i p = j)
  have pools := fun j : ℕ => slow_initial_prime_pool (B j) P₀ lam pp lp
    (fun p hp => (mem_filter.mp hp).2.1)
  let Q := fun j => (pools j).choose
  have sub (j) : Q j ⊆ B j := (pools j).choose_spec.1
  have upper (j) : reciprocalMass (Q j) ≤ lam+1/P₀ := (pools j).choose_spec.2.1
  have rest (j : ℕ) := (pools j).choose_spec.2.2.2
  let D := I.biUnion Q
  have info : ∀ p ∈ D, p ∈ S ∧ P₀ < (p:ℝ) := by
    intro p hp
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hp
    have h := mem_filter.mp (sub j hj)
    exact ⟨h.1,h.2.1⟩
  have dis : Disjoint A D := by
    refine disjoint_left.mpr fun p ha hd => ?_
    exact (not_lt_of_ge (mem_filter.mp ha).2) (info p hd).2
  have pair : Set.PairwiseDisjoint (↑I : Set ℕ) Q := by
    intro j _ k _ h
    refine disjoint_left.mpr fun p hj hk => h ?_
    exact (mem_filter.mp (sub j hj)).2.2.symm.trans (mem_filter.mp (sub k hk)).2.2
  refine ⟨A ∪ D, union_subset (filter_subset _ _) (fun p hp => (info p hp).1), ?_, ?_⟩
  · unfold reciprocalMass
    rw [sum_union dis]
    refine add_le_add le_rfl ?_
    dsimp only [D]
    rw [sum_biUnion pair]
    calc
      _ ≤ ∑ _j ∈ I, (lam+1/P₀) := sum_le_sum (fun j _ => upper j)
      _ = _ := by rw [sum_const, nsmul_eq_mul, show I.card = ⌊1/w⌋₊+1 from card_range _]
  intro p hp
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hp
  have big : P₀ < (p:ℝ) := lt_of_not_ge fun h =>
    hn (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hs,h⟩)))
  have hi : i p ∈ I := mem_range.mpr (Nat.lt_succ_of_le
    (Nat.floor_mono (div_le_div_of_nonneg_right (price p hs).2 wp.le)))
  have inc : Q (i p) ⊆ A ∪ D := fun q hq =>
    mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨i p,hi,hq⟩))
  have h := rest (i p) p (mem_filter.mpr ⟨hs,big,rfl⟩) (fun h => hn (inc h))
  refine ⟨big,Q (i p),inc,h.1,upper _,?_⟩
  intro q hq
  obtain ⟨qs,qb,eq⟩ := mem_filter.mp (sub _ hq)
  have band : ∀ a ∈ S, (i a:ℝ)*w ≤ z a ∧ z a < ((i a:ℝ)+1)*w := by
    intro a ha
    exact ⟨(le_div_iff₀ wp).mp (Nat.floor_le (div_nonneg (price a ha).1 wp.le)),
      (div_lt_iff₀ wp).mp (Nat.lt_floor_add_one _)⟩
  have b := band q qs
  rw [eq] at b
  exact ⟨qb,h.2 q hq,abs_le.mpr ⟨by linarith [band p hs],by linarith [band p hs]⟩⟩

theorem slow_cheapest_factors (S : Finset ℕ) (z : ℕ → ℝ) (k : ℕ) (hk : k ≤ S.card) :
    ∃ C ⊆ S, C.card = k ∧ (S.card:ℝ)*C.sum z ≤ (k:ℝ)*S.sum z := by
  classical
  have pick : ∃ C ⊆ S, C.card = k ∧ ∀ p ∈ C, ∀ q ∈ S \ C, z p ≤ z q := by
    induction k with
    | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
    | succ k ih =>
      obtain ⟨C,cs,ce,h⟩ := ih (by omega)
      have ne : (S \ C).Nonempty := card_pos.mp (by rw [card_sdiff cs]; omega)
      obtain ⟨p,hp,cheap⟩ := exists_min_image _ z ne
      obtain ⟨ps,pc⟩ := mem_sdiff.mp hp
      refine ⟨insert p C,insert_subset_iff.mpr ⟨ps,cs⟩,by rw [card_insert_of_not_mem pc,ce],?_⟩
      intro i hi q hq
      have qc : q ∈ S \ C := mem_sdiff.mpr ⟨(mem_sdiff.mp hq).1,
        fun a => (mem_sdiff.mp hq).2 (mem_insert_of_mem a)⟩
      rcases mem_insert.mp hi with rfl | b
      · exact cheap q qc
      · exact h i b q qc
  obtain ⟨C,cs,ce,h⟩ := pick
  refine ⟨C,cs,ce,?_⟩
  have b : (∑ p ∈ C, ∑ _q ∈ S \ C, z p) ≤ ∑ _p ∈ C, ∑ q ∈ S \ C, z q :=
    sum_le_sum fun p hp => sum_le_sum (h p hp)
  simp only [sum_const,nsmul_eq_mul,← mul_sum,card_sdiff cs,
    Nat.cast_sub (card_le_card cs),ce] at b
  have e : (S \ C).sum z + C.sum z = S.sum z := sum_sdiff cs
  rw [Nat.cast_sub hk] at b
  rw [← e]
  nlinarith only [b]

theorem slow_pruned_anchor (S : Finset ℕ) (z : ℕ → ℝ) (s δ θ : ℝ) (k : ℕ)
    (pr : ∀ p ∈ S, p.Prime) (pos : ∀ p ∈ S, 0 ≤ z p)
    (sp : 0 ≤ s) (su : s < 1) (dp : 0 < δ) (du : δ ≤ 1)
    (over : 2+δ < s+S.sum z)
    (quota : (k:ℝ) ≤ δ/64*S.card)
    (light : ∀ T ⊆ S, (T.filter (fun p => z p < θ)).sum z ≤ δ/64) :
    ∃ C ⊆ S, C.card = k ∧ ∃ D ⊆ S \ C, D.Nonempty ∧
      1+δ/4 < s+D.sum z ∧ ∀ p ∈ D, θ ≤ z p ∧
        (D.prod id)^2 ≤ (S \ C).prod id * p := by
  classical
  have sn : 0 < S.card := by
    by_contra! h
    have e := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    simp [e] at over
    linarith
  have sr : (0:ℝ) < S.card := by exact_mod_cast sn
  have sk : k ≤ S.card := by
    have a : (k:ℝ) ≤ S.card := quota.trans (by nlinarith)
    exact_mod_cast a
  obtain ⟨C,cs,ce,cheap⟩ := slow_cheapest_factors S z k sk
  have budget : C.sum z ≤ δ/64*S.sum z := by
    apply le_of_mul_le_mul_left _ sr
    exact cheap.trans ((mul_le_mul_of_nonneg_right quota (sum_nonneg pos)).trans (by apply le_of_eq; ring))
  let T := S \ C
  let R := T.filter (fun p => θ ≤ z p)
  have ts : T ⊆ S := fun _ h => (mem_sdiff.mp h).1
  have rt : R ⊆ T := filter_subset _ _
  have rs := rt.trans ts
  have eq : R.sum z + (T.filter (fun p => z p < θ)).sum z = T.sum z := by
    simpa only [R,not_le] using sum_filter_add_sum_filter_not T (fun p => θ ≤ z p) z
  have st : T.sum z + C.sum z = S.sum z := sum_sdiff cs
  have big : 2+δ/2 < s+R.sum z := by
    have a := mul_pos (show 0 < 1-δ/64 by linarith) (sub_pos.mpr over)
    nlinarith only [a,mul_nonneg dp.le sp,mul_nonneg dp.le (sub_nonneg.mpr du),
      dp,budget,eq,st,light T ts]
  obtain ⟨G,H,dis,un,g,h⟩ := atom_partition id R (fun p hp => (pr p (rs hp)).pos)
  have split : G.sum z + H.sum z = R.sum z := by rw [← sum_union dis,un]
  have prodle : R.prod id ≤ T.prod id := by
    have a : 1 ≤ (T \ R).prod id :=
      Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun p hp => (pr p (ts (mem_sdiff.mp hp).1)).ne_zero)
    calc
      _ ≤ (T \ R).prod id * R.prod id := by simpa only [one_mul] using Nat.mul_le_mul_right (R.prod id) a
      _ = _ := prod_sdiff rt
  have takeBlock (D : Finset ℕ) (sub : D ⊆ R) (sat : 1+δ/4 < s+D.sum z)
      (sq : ∀ p ∈ D, (D.prod id)^2 ≤ R.prod id * id p) :
      D.Nonempty ∧ ∀ p ∈ D, θ ≤ z p ∧ (D.prod id)^2 ≤ T.prod id * p := by
    constructor
    · by_contra em
      simp [not_nonempty_iff_eq_empty.mp em] at sat
      linarith
    · exact fun p hp => ⟨(mem_filter.mp (sub hp)).2,(sq p hp).trans (Nat.mul_le_mul_right p prodle)⟩
  refine ⟨C,cs,ce,?_⟩
  by_cases a : 1+δ/4 < s+G.sum z
  · have sub : G ⊆ R := un ▸ subset_union_left
    have b := takeBlock G sub a g
    exact ⟨G,sub.trans rt,b.1,a,b.2⟩
  · have sub : H ⊆ R := un ▸ subset_union_right
    have c : 1+δ/4 < s+H.sum z := by linarith
    have b := takeBlock H sub c h
    exact ⟨H,sub.trans rt,b.1,c,b.2⟩

theorem slow_strip_factorial_gain (m k : ℕ) (μ B C : ℝ)
    (mn : 0 ≤ μ) (bp : 0 < B)
    (rank : μ * Real.exp (C+1) ≤ k)
    (scale : 2*m + μ + 12*Real.log B ≤ k*C) :
    (2:ℝ)^(2*m) * Real.exp μ * B^12 * μ^k ≤ k.factorial := by
  have term : (k:ℝ)^k / k.factorial ≤ Real.exp k := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k+1))
    exact single_le_sum (f := fun i : ℕ => (k:ℝ)^i / i.factorial)
      (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_self _))
  have fact := (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos k : (0:ℝ) < k.factorial)).mp term
  have base : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have budget : (2:ℝ)^(2*m) * Real.exp μ * B^12 ≤ Real.exp (k*C) := by
    calc
      _ ≤ Real.exp 1 ^ (2*m) * Real.exp μ * B^12 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num) base _) (by positivity)) (by positivity)
      _ = Real.exp (2*m + μ + 12*Real.log B) := by
        rw [Real.exp_add,Real.exp_add,show (12:ℝ) = ((12:ℕ):ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log bp,← Real.exp_nat_mul]
        push_cast
        <;> ring_nf
      _ ≤ _ := Real.exp_le_exp.mpr scale
  apply le_of_mul_le_mul_left _ (Real.exp_pos (k:ℝ))
  calc
    _ ≤ Real.exp k * (Real.exp (k*C) * μ^k) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right budget (by positivity)) (by positivity)
    _ = (μ * Real.exp (C+1))^k := by
      rw [mul_pow,← Real.exp_nat_mul,← mul_assoc,← Real.exp_add,
        show (k:ℝ)+k*C = k*(C+1) by ring,mul_comm]
    _ ≤ (k:ℝ)^k := pow_le_pow_left₀ (by positivity) rank _
    _ ≤ _ := fact

theorem slow_short_pair_arithmetic (u v : ℕ) (T U L : ℝ)
    (up : 0 < u) (vp : 0 < v) (ut : (u:ℝ) ≤ T) (vt : (v:ℝ) ≤ T)
    (wp : 0 < U) (scale : Real.exp (L/13)*U ≤ T)
    (rough : ∀ p : ℕ, p.Prime → p ∣ u → U < (p:ℝ))
    (short : T^2*(u.gcd v:ℝ)/u/v < U) :
    u.Coprime v ∧ Real.exp (L/13) ≤ (v:ℝ) ∧ T^2/u/v ≤ U := by
  have a : (0:ℝ) < u := by exact_mod_cast up
  have b : (0:ℝ) < v := by exact_mod_cast vp
  have t := a.trans_le ut
  have bound : (u.gcd v:ℝ) < U := by
    refine lt_of_le_of_lt ?_ short
    rw [le_div_iff₀ b,le_div_iff₀ a]
    have m := mul_le_mul ut vt b.le t.le
    nlinarith only [mul_le_mul_of_nonneg_right m (Nat.cast_nonneg (u.gcd v) : (0:ℝ) ≤ _)]
  have cg : u.gcd v = 1 := by
    by_contra ne
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd ne
    have le : p ≤ u.gcd v := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left v up) d
    exact (not_lt_of_ge (Nat.cast_le.mpr le : (p:ℝ) ≤ _))
      (bound.trans (rough p hp (d.trans (Nat.gcd_dvd_left u v))))
  rw [cg,Nat.cast_one,mul_one] at short
  refine ⟨cg,?_,short.le⟩
  have h : T ≤ T^2/u := (le_div_iff₀ a).mpr (by nlinarith)
  have m := (div_lt_iff₀ b).mp short
  exact le_of_mul_le_mul_right (scale.trans (by linarith)) wp

theorem slow_large_rare_boundary (N e d p U : ℝ)
    (ep : 0 < e) (pp : 1 ≤ p) (up : 1 ≤ U)
    (space : e*d*U^2 ≤ N) (large : N < e^3*U^2)
    (escape : e*p < d) :
    p < e ∧ e^2 < N ∧ d*p ≤ N := by
  have up2 : 1 ≤ U^2 := by nlinarith
  have pos : 0 < d := (mul_pos ep (by linarith : 0 < p)).trans escape
  have ed : e*d ≤ N := (le_mul_of_one_le_right (mul_pos ep pos).le up2).trans space
  have de : d < e^2 := by
    apply lt_of_mul_lt_mul_left _ ep.le
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ U^2 by positivity)
    nlinarith only [space,large]
  have pe : p < e := lt_of_mul_lt_mul_left (by nlinarith only [escape,de]) ep.le
  have el : e < d := (le_mul_of_one_le_right ep.le pp).trans_lt escape
  exact ⟨pe,by nlinarith only [ed,mul_lt_mul_of_pos_left el ep],
    by nlinarith only [ed,mul_lt_mul_of_pos_left pe pos]⟩

theorem slow_no_rare_boundary (N K U H r : ℝ)
    (up : 0 < U) (kp : 0 ≤ K) (hp : 0 < H)
    (cut : K^3*U^2 ≤ N) (scale : U^2 ≤ N) (long : N ≤ H^2)
    (rk : r ≤ K) : r ≤ H/U := by
  have uh : U ≤ H := by nlinarith
  have cube : (K*U)^3 ≤ H^3 := by
    calc
      _ = K^3*U^2*U := by ring
      _ ≤ H^2*H := mul_le_mul (cut.trans long) uh up.le (sq_nonneg _)
      _ = _ := by ring
  apply (le_div_iff₀ up).mpr
  refine (mul_le_mul_of_nonneg_right rk up.le).trans ?_
  by_contra! h
  exact (not_lt_of_ge cube) (pow_lt_pow_left₀ h hp.le (by decide))

theorem slow_forbidden_bank_transfer (s M h d U : ℕ) (ell : ℝ) (R : Finset ℕ)
    (hp : 0 < h) (dp : 0 < d) (free : ∀ p ∈ primesTo U, ¬p ∣ d)
    (hu : 2 ≤ U) (vl : 20 ≤ Real.log (U:ℝ)) (el : 21 ≤ ell)
    (length : Real.exp (200*ell*Real.log (U:ℝ)) ≤ (M:ℝ)/↑(h*d))
    (avoid : ∀ r ∈ R, r.Prime ∧ U < r ∧ ¬r ∣ h*d ∧ (r:ℝ) ≤ ((M:ℝ)/↑(h*d))/U) :
    let S := fun t => (window t M).filter (fun b => h*d ∣ b ∧ ∀ p ∈ primesTo U, ¬p ∣ b/h)
    let T := (S s).filter (fun b => ∀ r ∈ R, ¬r ∣ b)
    let C := Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
    let ε := 5*Real.exp (9/10)*Real.exp (-90*ell) + 72*C*reciprocalMass R
    ε ≤ 1/2 → ((S 0).card:ℝ) ≤ (1+4*ε)*T.card := by
  classical
  intro S T C ε small
  let V := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
  let H := (M:ℝ)/↑(h*d)
  let D := fun r : ℕ => (window s M).filter
    (fun b => h*(d*r) ∣ b ∧ ∀ p ∈ primesTo U, ¬p ∣ b/h)
  have hn : 0 ≤ H := by unfold H; positivity
  have up : (2:ℝ) ≤ U := by exact_mod_cast hu
  have sub : S s ⊆ T ∪ R.biUnion D := by
    intro b hb
    by_cases ok : ∀ r ∈ R, ¬r ∣ b
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hb,ok⟩))
    simp only [not_forall,not_not] at ok
    obtain ⟨r,hr,rb⟩ := ok
    obtain ⟨bw,bd,rough⟩ := mem_filter.mp hb
    have cop := ((avoid r hr).1.coprime_iff_not_dvd.mpr (avoid r hr).2.2.1).symm
    refine mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨bw,?_,rough⟩⟩))
    rw [← mul_assoc]
    exact cop.mul_dvd_of_dvd_of_dvd bd rb
  have each (r : ℕ) (hr : r ∈ R) :
      ((D r).card:ℝ) ≤ 72*C*(H*V)*(1/(r:ℝ)) := by
    obtain ⟨pr,ru,_,cut⟩ := avoid r hr
    have rp : (0:ℝ) < r := by exact_mod_cast pr.pos
    have nr (p : ℕ) (pq : p ∈ primesTo U) : ¬p ∣ d*r := by
      obtain ⟨pl,pp⟩ := mem_filter.mp pq
      intro pd
      rcases (show Nat.Prime p from pp).dvd_mul.mp pd with l | l
      · exact free p pq l
      have e := (Nat.prime_dvd_prime_iff_eq pp pr).mp l
      have b := mem_range.mp pl
      omega
    have kp := Nat.mul_pos hp (Nat.mul_pos dp pr.pos)
    have kr : (0:ℝ) < ↑(h*(d*r)) := by exact_mod_cast kp
    have fl (x : ℕ) : ⌊(x:ℝ)/↑(h*(d*r))⌋₊ = x/(h*(d*r)) := by
      apply le_antisymm
      · apply (Nat.le_div_iff_mul_le kp).mpr
        have b := (le_div_iff₀ kr).mp (Nat.floor_le
          (show 0 ≤ (x:ℝ)/↑(h*(d*r)) by positivity))
        exact_mod_cast b
      · apply Nat.le_floor
        apply (le_div_iff₀ kr).mpr
        exact_mod_cast Nat.div_mul_le_self x (h*(d*r))
    have quot : (M:ℝ)/↑(h*(d*r)) = H/r := by
      simp only [H,div_div,Nat.cast_mul,mul_assoc]
    have len : (U:ℝ) ≤ (M:ℝ)/↑(h*(d*r)) := by
      rw [quot,le_div_iff₀ rp,mul_comm]
      exact (le_div_iff₀ (by linarith : (0:ℝ) < U)).mp cut
    have a := selberg_real_short_window ((s:ℝ)/↑(h*(d*r))) ((M:ℝ)/↑(h*(d*r)))
      U (by positivity) up len (primesTo U) (fun p pp pl =>
        mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.cast_le.mp pl)),pp⟩)
    rw [← add_div,← Nat.cast_add,fl,fl,quot] at a
    unfold D
    rw [anchor_exact_profile_quotient s M h (d*r) (primesTo U) hp (Nat.mul_pos dp pr.pos)
      (fun p pq => (mem_filter.mp pq).2) nr]
    refine a.trans ?_
    have mert : 1/Real.log (U:ℝ) ≤ C*V := prime_mertens_product_lower U hu
    convert mul_le_mul_of_nonneg_left mert (show 0 ≤ 72*(H/r) by positivity) using 1 <;> ring
  have loss : ((S s).card:ℝ) ≤ T.card + 72*C*(H*V)*reciprocalMass R := by
    have c := (card_le_card sub).trans ((card_union_le _ _).trans
      (add_le_add le_rfl card_biUnion_le))
    apply le_trans (Nat.cast_le.mpr c)
    rw [Nat.cast_add,Nat.cast_sum,reciprocalMass,mul_sum]
    exact add_le_add le_rfl (sum_le_sum each)
  have a := slow_profile_window 0 M h d U ell hp dp free hu vl el length
  have b := slow_profile_window s M h d U ell hp dp free hu vl el length
  have vp : 0 ≤ V := by
    apply prod_nonneg
    intro p hq
    have pp : p.Prime := (mem_filter.mp hq).2
    have po : (1:ℝ) ≤ p := by exact_mod_cast pp.pos
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr po)
  have cp : 0 ≤ C := (Real.exp_pos _).le
  have rn : 0 ≤ reciprocalMass R := sum_nonneg (fun _ _ => by positivity)
  refine slow_relative_count_comparison _ _ (H*V) ε (by unfold ε; positivity)
    small (mul_nonneg hn vp) ?_ ?_
  · have extra := mul_nonneg (show 0 ≤ 72*C*reciprocalMass R by positivity) (mul_nonneg hn vp)
    dsimp only [S,ε,H,V] at *
    linarith only [(abs_le.mp a).2,extra]
  · dsimp only [S,ε,H,V] at *
    linarith only [(abs_le.mp b).1,loss]

theorem slow_retained_rounding (A : Finset ℕ) (M s n : ℕ)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (retained : ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → p ≤ 4*n) :
    (tau A (window s M) : ℝ) ≤ weightedOptimum A (window s M) (primesTo (4*n)) +
      (primesTo (4*n)).card := by
  classical
  let I := window s M
  let P := primesTo (4*n)
  obtain ⟨x,box,eq⟩ := (product_lp_duality A I P).2.1
  let coeff := fun (b : I) (p : P) => (b.val.factorization p.val : ℝ)
  obtain ⟨Y,rows,cost⟩ := round_nonnegative_box coeff
    (fun p => ∑ b : I, x b.val*coeff b p) (fun b => x b.val)
    (fun _ _ => Nat.cast_nonneg _) (fun b => box b.val b.property) (fun _ => le_rfl)
  let B := Y.image (fun b : I => b.val)
  have sub : B ⊆ I := by
    intro b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    exact i.property
  have cb : (B.card : ℝ) ≤ (∑ b ∈ I, x b) + P.card := by
    rw [show B.card = Y.card from card_image_of_injective _ Subtype.val_injective]
    simpa only [Fintype.card_coe,sum_coe_sort] using cost
  let k := fun p => (∑ a ∈ A, a.factorization p) - ∑ b ∈ B, b.factorization p
  have slack (p : ℕ) (hp : p ∈ P) : (k p : ℝ) ≤ max (valuationDeficit A I x p) 0 := by
    have inc : (∑ b ∈ I, x b*(b.factorization p : ℝ)) ≤
        ∑ b ∈ B, (b.factorization p : ℝ) := by
      dsimp only [B]
      rw [sum_image (fun _ _ _ _ e => Subtype.ext e)]
      rw [← sum_coe_sort I (fun b => x b*(b.factorization p : ℝ))]
      exact rows ⟨p,hp⟩
    by_cases h : (∑ b ∈ B, b.factorization p) ≤ ∑ a ∈ A, a.factorization p
    · refine le_trans ?_ (le_max_left _ _)
      dsimp only [k,valuationDeficit]
      rw [Nat.cast_sub h,Nat.cast_sum,Nat.cast_sum]
      exact sub_le_sub_left inc _
    · have zero : k p = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge h)
      rw [zero,Nat.cast_zero]
      exact le_max_right _ _
  have repair : (tau A I : ℝ) ≤ B.card + ∑ p ∈ P, (k p : ℝ) := by
    have inc : ∑ p ∈ primesTo M, k p ≤ ∑ p ∈ P, k p := by
      calc
        _ = ∑ p ∈ (primesTo M ∩ P), k p := by
          symm
          refine sum_subset inter_subset_left ?_
          intro p pm out
          have pp : p.Prime := (mem_filter.mp pm).2
          have zero : ∑ a ∈ A, a.factorization p = 0 := by
            refine sum_eq_zero fun a ha => ?_
            apply Nat.eq_zero_of_not_pos
            intro hp
            have pd : p ∣ a := by
              simpa using (pp.pow_dvd_iff_le_factorization (bounds a ha).1.ne').mpr
                (show 1 ≤ a.factorization p from hp)
            exact out (mem_inter.mpr ⟨pm,mem_filter.mpr
              ⟨mem_range.mpr (Nat.lt_succ_of_le (retained a ha p pp pd)),pp⟩⟩)
          simp only [k,zero,Nat.zero_sub]
        _ ≤ _ := sum_le_sum_of_subset inter_subset_right
    have repairNat : tau A I ≤ B.card + ∑ p ∈ P, k p :=
      (tau_le_valuation_repair A M s B bounds sub).trans (add_le_add le_rfl inc)
    exact_mod_cast repairNat
  change (tau A I : ℝ) ≤ weightedOptimum A I P + P.card
  rw [← eq,productLPCost,add_right_comm]
  exact repair.trans (add_le_add cb (sum_le_sum slack))

theorem slow_restore_one (A : Finset ℕ) (M s a p : ℕ)
    (bounds : ∀ b ∈ insert a A, 0 < b ∧ b ≤ M)
    (fresh : a ∉ A) (pp : p.Prime) (pd : p ∣ a)
    (room : tau A (window s M) < p) :
    tau (insert a A) (window s M) ≤ tau A (window s M) + 2 := by
  classical
  let I := window s M
  have ab := bounds a (mem_insert_self _ _)
  have old : ∀ b ∈ A, 0 < b ∧ b ≤ M := fun b hb => bounds b (mem_insert_of_mem hb)
  have ap : ∀ b ∈ A, b ≠ 0 := fun b hb => (old b hb).1.ne'
  have ip (b : ℕ) (hb : b ∈ I) : b ≠ 0 := by
    have := (mem_Ioc.mp hb).1
    omega
  have full := admissible_of_covers ap ip (fun b hb => (old b hb).2)
    (whole_window_covers s old)
  have ne : (sizes I (Admissible A)).Nonempty := ⟨I.card,I,Finset.Subset.rfl,full,rfl⟩
  obtain ⟨B,sub,cov,eq⟩ := Nat.sInf_mem ne
  change B.card = tau A I at eq
  let h := a/p
  have prod : p*h = a := Nat.mul_div_cancel' pd
  have hp : 0 < h := Nat.div_pos (Nat.le_of_dvd ab.1 pd) pp.pos
  have cap := interval_multiple_capacity s M h p hp (prod.le.trans ab.2)
  have ex : ∃ b ∈ I, h ∣ b ∧ b ∉ B := by
    by_contra! no
    have inc : I.filter (h ∣ ·) ⊆ B := fun b hb =>
      no b (mem_filter.mp hb).1 (mem_filter.mp hb).2
    exact (not_le_of_gt room) ((cap.trans (card_le_card inc)).trans eq.le)
  obtain ⟨b,bi,hb,bn⟩ := ex
  have bp : ∀ x ∈ B, x ≠ 0 := fun x hx => ip x (sub hx)
  have paid (q : ℕ) : (∑ x ∈ A, x.factorization q) ≤ ∑ x ∈ B, x.factorization q := by
    have l := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr ap)
      (prod_ne_zero_iff.mpr bp)).mpr cov q
    rw [Nat.factorization_prod ap,Nat.factorization_prod bp,
      Finsupp.finset_sum_apply,Finsupp.finset_sum_apply] at l
    exact l
  have cost : (∑ q ∈ primesTo M, ((∑ x ∈ insert a A, x.factorization q) -
      ∑ x ∈ insert b B, x.factorization q)) ≤ 1 := by
    calc
      _ ≤ ∑ q ∈ primesTo M, if p = q then 1 else 0 := by
        refine sum_le_sum fun q _ => ?_
        rw [sum_insert fresh,sum_insert bn]
        have inc := (Nat.factorization_le_iff_dvd hp.ne' (ip b bi)).mpr hb q
        have fac := Nat.factorization_mul pp.ne_zero hp.ne'
        rw [prod] at fac
        have f : a.factorization q = (if p = q then 1 else 0) + h.factorization q := by
          rw [fac,Finsupp.add_apply,pp.factorization,Finsupp.single_apply]
        rw [f]
        have base := paid q
        omega
      _ ≤ 1 := by
        rw [sum_ite_eq]
        split <;> simp
  have step := tau_le_valuation_repair (insert a A) M s (insert b B) bounds
    (insert_subset bi sub)
  rw [card_insert_of_not_mem bn,eq] at step
  dsimp only [I] at step
  omega

theorem slow_restore_rows (A D : Finset ℕ) (M s n : ℕ)
    (bounds : ∀ a ∈ A ∪ D, 0 < a ∧ a ≤ M) (dis : Disjoint A D)
    (large : ∀ a ∈ D, ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ 4*n < p)
    (room : tau A (window s M) + 2*D.card ≤ 4*n) :
    tau (A ∪ D) (window s M) ≤ tau A (window s M) + 2*D.card := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a D ha ih =>
    rw [card_insert_of_not_mem ha] at room ⊢
    have e : A ∪ insert a D = insert a (A ∪ D) := by ext x; simp
    rw [e] at bounds ⊢
    have ds : Disjoint A D := dis.mono_right (subset_insert _ _)
    have prev := ih (fun x hx => bounds x (mem_insert_of_mem hx)) ds
      (fun x hx => large x (mem_insert_of_mem hx)) (by omega)
    obtain ⟨p,pp,pd,gt⟩ := large a (mem_insert_self _ _)
    have fresh : a ∉ A ∪ D := by
      intro h
      rcases mem_union.mp h with l | l
      · exact disjoint_left.mp dis l (mem_insert_self _ _)
      · exact ha l
    exact (slow_restore_one (A ∪ D) M s a p bounds fresh pp pd (by omega)).trans (by omega)

theorem slow_integer_reduction (ε : ℝ) (ep : 0 < ε) (eu : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Finset ℕ) (M s : ℕ), A.card = n →
      (∀ a ∈ A, 0 < a ∧ a ≤ M) →
      let R := A.filter (fun a => ∀ p ∈ a.primeFactors, p ≤ 4*n)
      ((R.card:ℝ) ≤ ε*n/12 → tau R (window s M) ≤ 12*R.card) →
      (ε*n/12 < (R.card:ℝ) → ∀ w : ℕ → ℝ,
        (∀ p ∈ primesTo (4*n), 0 ≤ w p ∧ w p ≤ 1) →
        objective R (window s M) (load (primesTo (4*n))
          (fun b p => (b.factorization p : ℝ)) w) ≤ 2*R.card + ε*n/2) →
      (tau A (window s M):ℝ) ≤ (2+ε)*n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (prime_count_sublinear (ε/8) (by positivity))
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn np
  intro A M s size bounds R tiny dual
  let D := A \ R
  let I := window s M
  have sub : R ⊆ A := filter_subset _ _
  have un : R ∪ D = A := union_sdiff_of_subset sub
  have dis : Disjoint R D := disjoint_left.mpr fun _ hr hd => (mem_sdiff.mp hd).2 hr
  have total : R.card + D.card = n := by rw [← card_union_of_disjoint dis,un,size]
  have peel : ∀ a ∈ D, ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ 4*n < p := by
    intro a ha
    obtain ⟨aa,nr⟩ := mem_sdiff.mp ha
    have bad : ¬∀ p ∈ a.primeFactors, p ≤ 4*n := fun h => nr (mem_filter.mpr ⟨aa,h⟩)
    simp only [not_forall,not_le] at bad
    obtain ⟨p,hp,gt⟩ := bad
    have pr := Nat.mem_primeFactors.mp hp
    exact ⟨p,pr.1,pr.2.1,gt⟩
  have core : (tau R I:ℝ) ≤ 2*R.card + ε*n := by
    rcases le_or_gt (R.card:ℝ) (ε*n/12) with h | h
    · have a : (tau R I:ℝ) ≤ 12*R.card := by exact_mod_cast tiny h
      linarith [Nat.cast_nonneg (α:=ℝ) R.card]
    have round := slow_retained_rounding R M s n (fun a ha => bounds a (sub ha))
      (fun a ha p pp pd => (mem_filter.mp ha).2 p
        (Nat.mem_primeFactors.mpr ⟨pp,pd,(bounds a (sub ha)).1.ne'⟩))
    obtain ⟨w,box,eq⟩ := (product_lp_duality R I (primesTo (4*n))).1
    have primes := (div_le_iff₀ (by positivity : (0:ℝ) < ((4*n:ℕ):ℝ))).mp
      (hN (4*n) (by omega))
    push_cast at primes
    change (tau R I:ℝ) ≤ weightedOptimum R I (primesTo (4*n)) + _ at round
    rw [eq] at round
    dsimp only [I] at round ⊢
    linarith only [round,dual h w box,primes]
  have count : (R.card:ℝ) + D.card = n := by exact_mod_cast total
  have room : tau R I + 2*D.card ≤ 4*n := by
    have a : (tau R I:ℝ) + 2*D.card ≤ 4*n := by
      nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    exact_mod_cast a
  have restore := slow_restore_rows R D M s n (by rwa [un]) dis peel room
  rw [un] at restore
  have a : (tau A I:ℝ) ≤ tau R I + 2*D.card := by exact_mod_cast restore
  change (tau A I:ℝ) ≤ _
  linarith only [a,core,count]

theorem slow_rank_cutoff (η A : ℝ) (ep : 0 < η) (ap : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B μ : ℝ) (m : ℕ),
      0 < B → 1 ≤ Real.log B → 0 ≤ μ → μ ≤ A*Real.log B →
      C*Real.log B ≤ m →
      let k := ⌊η*m/2⌋₊
      k+1 ≤ ⌊η*m⌋₊ ∧ η*m/3 ≤ (k:ℝ) ∧
        (2:ℝ)^(2*m) * Real.exp μ * B^12 * μ^k ≤ k.factorial := by
  let c := 12/η
  let E := Real.exp (c+1)
  have cp : 0 < c := by unfold c; positivity
  have ee : 0 < E := Real.exp_pos _
  let C := A+12+(6+3*A*E)/η
  refine ⟨C,by unfold C; positivity,?_⟩
  intro B μ m bp bl mn ma cm k
  have lp : 0 ≤ Real.log B := by linarith
  have ec : 6+3*A*E ≤ C*η := by
    unfold C
    rw [add_mul,div_mul_cancel₀ _ ep.ne']
    linarith [mul_nonneg (by linarith : 0 ≤ A+12) ep.le]
  have low : 6+3*μ*E ≤ η*m := by
    have a := mul_le_mul_of_nonneg_right ec lp
    have b := mul_le_mul_of_nonneg_left cm ep.le
    have d := mul_le_mul_of_nonneg_right ma ee.le
    linarith only [a,b,d,bl]
  have h : 6 ≤ η*m := by linarith [mul_nonneg mn ee.le]
  have f : η*m/2 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have g : (k:ℝ) ≤ η*m/2 := Nat.floor_le (by positivity)
  have big : η*m/3 ≤ (k:ℝ) := by linarith
  refine ⟨Nat.le_floor (by push_cast; linarith),big,?_⟩
  refine slow_strip_factorial_gain m k μ B c mn bp (by change μ*E ≤ _; linarith) ?_
  have ac : A+12 ≤ C := le_add_of_nonneg_right (by positivity : 0 ≤ (6+3*A*E)/η)
  have b := (mul_le_mul_of_nonneg_right ac lp).trans cm
  have cc : c*η = 12 := div_mul_cancel₀ _ ep.ne'
  have r := mul_le_mul_of_nonneg_right big cp.le
  linarith only [b,ma,r,show c*η*m = 12*m by rw [cc],Nat.cast_nonneg (α:=ℝ) m]

theorem slow_rank_strip_anchor (δ A : ℝ) (dp : 0 < δ) (du : δ ≤ 1) (ap : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B μ θ s : ℝ) (m : ℕ) (S : Finset ℕ) (z : ℕ → ℝ),
      0 < B → 1 ≤ Real.log B → 0 ≤ μ → μ ≤ A*Real.log B →
      C*Real.log B ≤ m → m ≤ S.card → S.card < 2*m →
      (∀ p ∈ S, p.Prime) → (∀ p ∈ S, 0 ≤ z p) → 0 ≤ s → s < 1 →
      2+δ < s+S.sum z → 0 ≤ θ →
      (θ*S.card ≤ δ/64 ∨ ∀ p ∈ S, θ ≤ z p) →
      let k := ⌊δ/64*m/2⌋₊
      (2:ℝ)^(2*m) * Real.exp μ * B^12 * μ^k ≤ k.factorial ∧
      ∃ O ⊆ S, k+1 ≤ O.card ∧ ∃ D ⊆ S \ O, D.Nonempty ∧ D.card < 2*m ∧
        1+δ/4 < s+D.sum z ∧ ∀ p ∈ D, θ ≤ z p ∧ (D.prod id)^2 ≤ (S \ O).prod id * p := by
  obtain ⟨C,cp,cut⟩ := slow_rank_cutoff (δ/64) A (by positivity) ap
  refine ⟨C,cp,?_⟩
  intro B μ θ s m S z bp bl mn ma cm ms sm pr pos sp su over tp test k
  obtain ⟨om,_,gain⟩ := cut B μ m bp bl mn ma cm
  have quota : (⌊δ/64*m⌋₊:ℝ) ≤ δ/64*S.card :=
    (Nat.floor_le (by positivity : 0 ≤ δ/64*m)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ms) (by positivity))
  have light (T : Finset ℕ) (ts : T ⊆ S) :
      (T.filter (fun p => z p < θ)).sum z ≤ δ/64 := by
    rcases test with cheap | allHigh
    · let L := T.filter (fun p => z p < θ)
      have ls : L ⊆ S := (filter_subset _ _).trans ts
      calc
        _ ≤ ∑ _p ∈ L, θ := sum_le_sum fun p hp => (mem_filter.mp hp).2.le
        _ = θ*L.card := by rw [sum_const,nsmul_eq_mul,mul_comm]
        _ ≤ θ*S.card := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ls)) tp
        _ ≤ _ := cheap
    · have e : T.filter (fun p => z p < θ) = ∅ := by
        apply not_nonempty_iff_eq_empty.mp
        rintro ⟨p,hp⟩
        exact (not_lt_of_ge (allHigh p (ts (mem_filter.mp hp).1))) (mem_filter.mp hp).2
      rw [e,sum_empty]
      positivity
  obtain ⟨O,os,oe,D,sub,ne,sat,root⟩ :=
    slow_pruned_anchor S z s δ θ _ pr pos sp su dp du over quota light
  have ds : D ⊆ S := fun p hp => (mem_sdiff.mp (sub hp)).1
  exact ⟨gain,O,os,om.trans oe.ge,D,sub,ne,(card_le_card ds).trans_lt sm,sat,root⟩

theorem slow_significant_prime_pools (s M k : ℕ) (A : Finset ℕ) (z : ℕ → ℝ)
    (U P₀ κ t lam : ℝ) (mp : 0 < M) (up : 0 < U) (pp : 0 < P₀)
    (kp : 0 < κ) (tp : 0 < t) (lp : 0 < lam)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1)
    (bank : A ⊆ window 0 M) (half : 2*A.card ≤ M) (ne : A.Nonempty)
    (high : 2 ≤ (k:ℝ)*κ) (room : ((k:ℝ)+1)*(1/U) ≤ t)
    (tail : (3:ℝ)^(k+1)*t ≤ 1/2)
    (budget : (k.factorial:ℝ)*((A.card:ℝ)*(Real.exp 1*8+Real.log ((M:ℝ)/A.card))) +
      P₀^k + P₀^(k+1) < (M:ℝ)*t^k/2)
    (good : 0 ≤ objective A (window s M) (cappedLoad (primesTo M)
      (fun p j => min (z p * (j:ℝ)) 1))) :
    let S := (primesTo M).filter (fun p : ℕ => U < (p:ℝ) ∧ κ < z p)
    ∃ E ⊆ S, reciprocalMass E < 2*t + (⌊1/κ^2⌋₊+1 : ℕ)*(lam+1/P₀) ∧
      ∀ p ∈ S \ E, P₀ < (p:ℝ) ∧ ∀ D : Finset ℕ,
        ∃ Q ⊆ E \ D, lam - (D.card:ℝ)*(1/P₀) ≤ reciprocalMass Q ∧
          reciprocalMass Q ≤ lam+1/P₀ ∧
          ∀ q ∈ Q, P₀ < (q:ℝ) ∧ q < p ∧ |z q-z p| ≤ κ^2 := by
  intro S
  have small : reciprocalMass (S.filter (fun p => (p:ℝ) ≤ P₀)) < 2*t := by
    by_contra! h
    have r : (k:ℝ)*(1/U) ≤ t := by linarith [one_div_pos.mpr up]
    have u : 1/U ≤ t := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (one_div_pos.mpr up).le]
    have eq : S.filter (fun p : ℕ => (p:ℝ) ≤ P₀) = (primesTo M).filter
        (fun p : ℕ => U < (p:ℝ) ∧ (p:ℝ) ≤ P₀ ∧ κ < z p) := by
      ext p
      simp only [S,mem_filter]
      tauto
    rw [eq] at h
    have bound := slow_small_pool_entropy s M k A z U P₀ κ (2*t) mp up pp.le
      (by positivity) price bank half ne high (by linarith) good h
    have lo := pow_le_pow_left₀ tp.le (show t ≤ 2*t-k*(1/U) by linarith) k
    have hi : (2*t+1/U)^(k+1) ≤ t^k/2 := by
      calc
        _ ≤ (3*t)^(k+1) := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = (3^(k+1)*t)*t^k := by rw [mul_pow,pow_succ t]; ring
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right tail (pow_nonneg tp.le k)]
    have diff : t^k/2 ≤ (2*t-k*(1/U))^k - (2*t+1/U)^(k+1) := by linarith
    linarith only [budget,bound,mul_le_mul_of_nonneg_left diff (Nat.cast_nonneg (α := ℝ) M)]
  obtain ⟨E,es,mass,pools⟩ := slow_rare_regular_split S z P₀ lam (κ^2) pp lp
    (by positivity) (fun p hp => price p (mem_filter.mp hp).1)
  refine ⟨E,es,by linarith only [mass,small],?_⟩
  intro p hp
  obtain ⟨big,Q,qe,lo,hi,prop⟩ := pools p hp
  refine ⟨big,?_⟩
  intro D
  refine ⟨Q \ D,fun _ h => mem_sdiff.mpr ⟨qe (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩,?_,?_,
    fun q hq => prop q (mem_sdiff.mp hq).1⟩
  · have lost : reciprocalMass (Q ∩ D) ≤ (D.card:ℝ)*(1/P₀) := by
      unfold reciprocalMass
      calc
        _ ≤ ∑ _q ∈ Q ∩ D, 1/P₀ := sum_le_sum fun q hq =>
          by simpa [one_div] using one_div_le_one_div_of_le pp (prop q (mem_inter.mp hq).1).1.le
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (show Q ∩ D ⊆ D from fun _ h => (mem_inter.mp h).2))) (by positivity)
    have split : reciprocalMass (Q \ D) + reciprocalMass (Q ∩ D) = reciprocalMass Q := by
      unfold reciprocalMass
      have dis : Disjoint (Q \ D) (Q ∩ D) := disjoint_left.mpr fun _ a b =>
        (mem_sdiff.mp a).2 (mem_inter.mp b).2
      have eq : (Q \ D) ∪ (Q ∩ D) = Q := by
        ext q
        simp only [mem_union,mem_sdiff,mem_inter]
        tauto
      rw [← sum_union dis,eq]
    linarith
  · apply le_trans _ hi
    unfold reciprocalMass
    exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_sdiff.mp h).1) (fun _ _ _ => by positivity)

theorem slow_integer_obstruction (ε : ℝ) (ep : 0 < ε) (eu : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Finset ℕ) (M s : ℕ), A.card = n → 4*n ≤ M →
      (∀ a ∈ A, 0 < a ∧ a ≤ M) →
      (2+ε)*n < (tau A (window s M):ℝ) →
      ∃ B ⊆ A, ε*n/16 ≤ (B.card:ℝ) ∧ ∃ z : ℕ → ℝ,
        (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) ∧
        (2+ε/4)*B.card < objective B (window s M) (cappedLoad (primesTo M)
          (fun p j => min (z p * (j:ℝ)) 1)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (prime_count_sublinear (ε/8) (by positivity))
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0,
    eventually_ge_atTop ⌈16/ε⌉₊] with n hn np large
  intro A M s size wide bounds bad
  let R := A.filter (fun a => ∀ p ∈ a.primeFactors, p ≤ 4*n)
  let D := A \ R
  let I := window s M
  have sub : R ⊆ A := filter_subset _ _
  have un : R ∪ D = A := union_sdiff_of_subset sub
  have dis : Disjoint R D := disjoint_left.mpr fun _ hr hd => (mem_sdiff.mp hd).2 hr
  have total : R.card + D.card = n := by rw [← card_union_of_disjoint dis,un,size]
  have peel : ∀ a ∈ D, ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ 4*n < p := by
    intro a ha
    obtain ⟨aa,nr⟩ := mem_sdiff.mp ha
    have bad : ¬∀ p ∈ a.primeFactors, p ≤ 4*n := fun h => nr (mem_filter.mpr ⟨aa,h⟩)
    simp only [not_forall,not_le] at bad
    obtain ⟨p,hp,gt⟩ := bad
    have pr := Nat.mem_primeFactors.mp hp
    exact ⟨p,pr.1,pr.2.1,gt⟩
  have en : 16 ≤ ε*n := by
    have h : 16/ε ≤ (n:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr large)
    linarith [(div_le_iff₀ ep).mp h]
  have en' := mul_le_mul_of_nonneg_right eu (Nat.cast_nonneg (α := ℝ) n)
  let k := ⌊ε*n/8⌋₊
  have ku : (k:ℝ) ≤ ε*n/8 := Nat.floor_le (by positivity)
  have kl : ε*n/16 ≤ (k:ℝ) := by
    have h : ε*n/8 < (k:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have kn : k ≤ A.card := by
    rw [size]
    exact Nat.cast_le.mp (show (k:ℝ) ≤ n by linarith)
  obtain ⟨T,ts,tc,_⟩ := slow_cheapest_factors A (fun _ => 0) k kn
  let B := R ∪ T
  have bs : B ⊆ A := union_subset sub ts
  have rb : R ⊆ B := subset_union_left
  have low : ε*n/16 ≤ (B.card:ℝ) := by
    apply kl.trans
    rw [← tc]
    exact Nat.cast_le.mpr (card_le_card (show T ⊆ B from subset_union_right))
  have bu : (B.card:ℝ) ≤ R.card + (k:ℝ) := by
    rw [← tc]
    exact_mod_cast card_union_le R T
  have bn : B.card ≤ n := by rw [← size]; exact card_le_card bs
  have round := slow_retained_rounding R M s n (fun a ha => bounds a (sub ha))
    (fun a ha p pp pd => (mem_filter.mp ha).2 p
      (Nat.mem_primeFactors.mpr ⟨pp,pd,(bounds a (sub ha)).1.ne'⟩))
  obtain ⟨w,box,eq⟩ := (product_lp_duality R I (primesTo (4*n))).1
  have primes := (div_le_iff₀ (by positivity : (0:ℝ) < ((4*n:ℕ):ℝ))).mp
    (hN (4*n) (by omega))
  push_cast at primes
  change (tau R I:ℝ) ≤ weightedOptimum R I (primesTo (4*n)) + _ at round
  rw [eq] at round
  let P := primesTo (4*n)
  let z := fun p => if p ∈ P then w p else 0
  have box' : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1 := by
    intro p _
    by_cases h : p ∈ P
    · simpa only [z,if_pos h] using box p h
    · simp [z,h]
  refine ⟨B,bs,low,z,box',?_⟩
  have inc : P ⊆ primesTo M := by
    intro p hp
    obtain ⟨h,pr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp h).trans_le (Nat.succ_le_succ wide)),pr⟩
  have same : load P (fun b p => (b.factorization p : ℝ)) w =
      (fun b : ℕ => ∑ p ∈ primesTo M, z p * (b.factorization p : ℝ)) := by
    funext b
    unfold load
    calc
      _ = ∑ p ∈ P, z p * (b.factorization p : ℝ) := sum_congr rfl fun p hp => by simp [z,hp]
      _ = _ := sum_subset inc (fun p _ h => by simp [z,h])
  have cap := objective_le_capped B M s (primesTo M) z (fun a ha => bounds a (bs ha))
    (fun p hp => (mem_filter.mp hp).2) (fun p hp => (box' p hp).1)
  refine lt_of_lt_of_le ?_ cap
  rw [← same]
  by_contra! h
  have mono : objective R I (load P (fun b p => (b.factorization p : ℝ)) w) ≤
      objective B I (load P (fun b p => (b.factorization p : ℝ)) w) := by
    unfold objective load
    exact sub_le_sub (sum_le_sum_of_subset_of_nonneg rb (fun a _ _ =>
      sum_nonneg fun p hp => mul_nonneg (box p hp).1 (by positivity))) le_rfl
  have core : (tau R I:ℝ) ≤ 2*R.card + ε*n := by
    have bb := mul_le_mul_of_nonneg_left (show (B.card:ℝ) ≤ n by exact_mod_cast bn) ep.le
    change objective B I (load P (fun b p => (b.factorization p : ℝ)) w) ≤ _ at h
    change (tau R I:ℝ) ≤ objective R I (load P (fun b p => (b.factorization p : ℝ)) w) + _ at round
    linarith only [round,mono,h,primes,bu,ku,bb]
  have count : (R.card:ℝ) + D.card = n := by exact_mod_cast total
  have room : tau R I + 2*D.card ≤ 4*n := by
    have a : (tau R I:ℝ) + 2*D.card ≤ 4*n := by
      nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    exact_mod_cast a
  have restore := slow_restore_rows R D M s n (by rwa [un]) dis peel room
  rw [un] at restore
  have a : (tau A I:ℝ) ≤ tau R I + 2*D.card := by exact_mod_cast restore
  change (2+ε)*n < (tau A I:ℝ) at bad
  linarith only [a,core,count,bad]

theorem slow_two_rank_strips (δ A : ℝ) (dp : 0 < δ) (du : δ ≤ 1) (ap : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B X μ θ s : ℝ) (m U N : ℕ) (S : Finset ℕ) (z : ℕ → ℝ),
      0 < B → 1 ≤ Real.log B → 1 ≤ Real.log X → 0 ≤ μ → μ ≤ A*Real.log X →
      C*Real.log X ≤ m → m ≤ S.card → S.card < 2*m →
      (∀ p ∈ S, p.Prime ∧ U < p) → S.prod id ≤ N →
      (∀ p ∈ S, 0 ≤ z p) → 0 ≤ s → s < 1 → 2+δ/2 < s+S.sum z →
      ((X = B ∧ θ = δ/(128*B^3) ∧ (S.card:ℝ) ≤ B^3) ∨
       (X = Real.log B ∧ θ = 1/X^2 ∧ ∀ p ∈ S, θ ≤ z p)) →
      let k := ⌊δ/2/64*m/2⌋₊
      (2:ℝ)^(2*m) * Real.exp μ * X^12 * μ^k ≤ k.factorial ∧
      ∃ D ⊆ S, D.Nonempty ∧ D.card < 2*m ∧ 1+δ/8 < s+D.sum z ∧
        (∀ p ∈ D, θ ≤ z p ∧ U*(D.prod id)^2 ≤ N*p) ∧
        ∃ V ⊆ S \ D, V.card = k ∧ U*D.prod id*V.prod id ≤ N := by
  obtain ⟨C,cp,cut⟩ := slow_rank_strip_anchor (δ/2) A (by positivity) (by linarith) ap
  refine ⟨C,cp,?_⟩
  intro B X μ θ s m U N S z bp bl xl mn ma cm ms sm pr size pos sp su over test k
  have xp : 0 < X := by
    rcases test with ⟨e,_,_⟩ | ⟨e,_,_⟩ <;> rw [e] <;> linarith
  have threshold : 0 ≤ θ ∧ (θ*S.card ≤ δ/2/64 ∨ ∀ p ∈ S, θ ≤ z p) := by
    rcases test with ⟨e,rfl,card⟩ | ⟨_,rfl,allHigh⟩
    · refine ⟨by positivity,Or.inl ?_⟩
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity : 0 < 128*B^3)).mpr
      linarith only [mul_le_mul_of_nonneg_left card dp.le]
    · exact ⟨by positivity,Or.inr allHigh⟩
  obtain ⟨gain,O,os,oc,D,ds,ne,dc,sat,root⟩ := cut X μ θ s m S z xp xl mn ma cm ms sm
    (fun p hp => (pr p hp).1) pos sp su over threshold.1 threshold.2
  change k+1 ≤ O.card at oc
  obtain ⟨V,vo,vc,_⟩ := slow_cheapest_factors O z k (by omega)
  have room : U ≤ (O \ V).prod id := by
    have nonempty : (O \ V).Nonempty := card_pos.mp (by rw [card_sdiff vo]; omega)
    obtain ⟨q,hq⟩ := nonempty
    have a : 1 ≤ ((O \ V).erase q).prod id := prod_pos fun p hp =>
      (pr p (os (mem_sdiff.mp (mem_erase.mp hp).2).1)).1.pos
    calc
      U ≤ q := (pr q (os (mem_sdiff.mp hq).1)).2.le
      _ ≤ ((O \ V).erase q).prod id * q := by simpa using Nat.mul_le_mul_right q a
      _ = _ := prod_erase_mul _ id hq
  have one : 1 ≤ V.prod id := prod_pos fun p hp => (pr p (os (vo hp))).1.pos
  have whole : U*(S \ O).prod id*V.prod id ≤ N := by
    calc
      _ = (S \ O).prod id*(U*V.prod id) := by ring
      _ ≤ (S \ O).prod id*((O \ V).prod id*V.prod id) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ room)
      _ = S.prod id := by rw [prod_sdiff vo,prod_sdiff os]
      _ ≤ N := size
  have base : U*(S \ O).prod id ≤ N := by
    apply le_trans _ whole
    simpa only [mul_one] using Nat.mul_le_mul_left (U*(S \ O).prod id) one
  refine ⟨gain,D,fun _ h => (mem_sdiff.mp (ds h)).1,ne,dc,by linarith only [sat],?_,
    V,?_,vc,?_⟩
  · intro p hp
    refine ⟨(root p hp).1,?_⟩
    calc
      _ ≤ U*((S \ O).prod id*p) := Nat.mul_le_mul_left _ (root p hp).2
      _ = U*(S \ O).prod id*p := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ base
  · intro p hp
    exact mem_sdiff.mpr ⟨os (vo hp),fun hd => (mem_sdiff.mp (ds hd)).2 (vo hp)⟩
  · have one' : 1 ≤ ((S \ O) \ D).prod id := prod_pos fun p hp =>
      (pr p (mem_sdiff.mp (mem_sdiff.mp hp).1).1).1.pos
    have le : D.prod id ≤ (S \ O).prod id := by
      have h := Nat.mul_le_mul_right (D.prod id) one'
      rwa [one_mul,prod_sdiff ds] at h
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)) whole

theorem slow_second_maximum_replacements (G E : Finset ℕ) (z : ℕ → ℝ)
    (κ lam P₀ σ : ℝ) (M p r : ℕ) (L : List ℕ)
    (lp : 0 < lam) (pp : 0 < P₀) (root : p ∈ G)
    (rows : ∀ a ∈ L, a ∈ G ∧ a ≤ r)
    (pool : ∀ a ∈ G, ∀ D : Finset ℕ, ∃ Q ⊆ E \ D,
      lam - (D.card:ℝ)*(1/P₀) ≤ reciprocalMass Q ∧
      reciprocalMass Q ≤ lam+1/P₀ ∧ ∀ q ∈ Q, P₀ < (q:ℝ) ∧ q < a ∧ |z q-z a| ≤ κ^2)
    (loss : (L.length:ℝ)*(1/P₀) ≤ lam/2)
    (fit : p*L.prod*r ≤ M)
    (rounding : ((L.length:ℝ)+1)*κ^2 ≤ σ/2)
    (over : 1+σ < z p + (L.map z).sum) :
    ∃ Q ⊆ E, ∃ F : ℕ → Finset (Finset ℕ),
      (∀ q ∈ Q, P₀ < (q:ℝ) ∧ q < p ∧ ∀ D ∈ F q,
        D ⊆ E \ {q} ∧ D.card = L.length ∧ (∀ b ∈ D, P₀ < (b:ℝ) ∧ b < r) ∧
        q*D.prod id*r ≤ M ∧ 1+σ/2 < z q + D.sum z) ∧
      (lam/2)^(L.length+1) ≤ (L.length.factorial:ℝ) *
        ∑ q ∈ Q, ∑ D ∈ F q, 1/((q:ℝ)*((D.prod id:ℕ):ℝ)) := by
  classical
  let w := fun D : Finset ℕ => 1/((D.prod id:ℕ):ℝ)
  let F := fun (q : ℕ) (l : List ℕ) => (E.erase q).powerset.filter fun D =>
    D.card = l.length ∧ (∀ b : ℕ, b ∈ D → P₀ < (b:ℝ) ∧ b < r) ∧ D.prod id ≤ l.prod ∧
      (l.map z).sum ≤ D.sum z + (l.length:ℝ)*κ^2
  have inside (q : ℕ) (l : List ℕ) (D : Finset ℕ) (h : D ∈ F q l) :
      D ⊆ E.erase q := mem_powerset.mp (mem_filter.mp h).1
  have mass (q : ℕ) (l : List ℕ) (len : l.length ≤ L.length)
      (ok : ∀ a ∈ l, a ∈ G ∧ a ≤ r) :
      (lam/2)^l.length ≤ (l.length.factorial:ℝ) * ∑ D ∈ F q l, w D := by
    induction l with
    | nil =>
      have h : (∅ : Finset ℕ) ∈ F q [] := by simp [F]
      have a := single_le_sum (f := w) (fun D _ => by unfold w; positivity) h
      simpa [w] using a
    | cons a l ih =>
      have ha := ok a (by simp)
      have recBound := ih (by simp at len; omega) (fun b hb => ok b (by simp [hb]))
      let T := F q l
      let S := F q (a::l)
      have step (D : Finset ℕ) (hd : D ∈ T) :
          lam/2*w D ≤ ∑ W ∈ S, if D ⊆ W then w W else 0 := by
        obtain ⟨dc,lim,prod,price⟩ := (mem_filter.mp hd).2
        obtain ⟨R,sub,lower,_,close⟩ := pool a ha.1 (insert q D)
        have sz : (insert q D).card ≤ L.length := by
          have b := card_insert_le q D
          simp only [List.length_cons] at len
          omega
        have left : lam/2 ≤ reciprocalMass R := by
          linarith only [lower,loss,mul_le_mul_of_nonneg_right
            (show ((insert q D).card:ℝ) ≤ L.length by exact_mod_cast sz) (one_div_pos.mpr pp).le]
        have fresh (b : ℕ) (hb : b ∈ R) : b ≠ q ∧ b ∉ D := by
          simpa only [mem_insert,not_or] using (mem_sdiff.mp (sub hb)).2
        have add (b : ℕ) (hb : b ∈ R) : insert b D ∈ S := by
          obtain ⟨big,lt,near⟩ := close b hb
          have bn := (fresh b hb).2
          refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset
            (mem_erase.mpr ⟨(fresh b hb).1,(mem_sdiff.mp (sub hb)).1⟩) (inside q l D hd)),?_,?_,?_,?_⟩
          · rw [card_insert_of_not_mem bn,dc,List.length_cons]
          · intro c hc
            rcases mem_insert.mp hc with e|h
            · subst c; exact ⟨big,lt.trans_le ha.2⟩
            · exact lim c h
          · rw [prod_insert bn,List.prod_cons]
            exact Nat.mul_le_mul lt.le prod
          · rw [sum_insert bn,List.map_cons,List.sum_cons,List.length_cons]
            push_cast
            linarith only [price,(abs_le.mp near).1]
        have inj : Set.InjOn (fun b => insert b D) (↑R : Set ℕ) := by
          intro b hb c _ e
          change insert b D = insert c D at e
          have h : b ∈ insert c D := by rw [← e]; exact mem_insert_self _ _
          exact (mem_insert.mp h).resolve_right (fresh b hb).2
        calc
          _ ≤ reciprocalMass R * w D := mul_le_mul_of_nonneg_right left (by unfold w; positivity)
          _ = ∑ W ∈ R.image (fun b => insert b D), if D ⊆ W then w W else 0 := by
            unfold reciprocalMass
            rw [sum_mul,sum_image inj]
            refine sum_congr rfl fun b hb => ?_
            rw [if_pos (subset_insert b D)]
            unfold w
            rw [prod_insert (fresh b hb).2,Nat.cast_mul]
            simp only [id_eq,one_div,mul_inv_rev]
            ring
          _ ≤ _ := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro W hw
              obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
              exact add b hb
            · intro W _ _
              unfold w
              split <;> positivity
      have count (W : Finset ℕ) (hw : W ∈ S) :
          (∑ D ∈ T, if D ⊆ W then w W else 0) ≤ ((l.length:ℝ)+1)*w W := by
        have wc : W.card = l.length+1 := (mem_filter.mp hw).2.1
        have inc : T.filter (fun D => D ⊆ W) ⊆ W.image (fun b => W.erase b) := by
          intro D hd
          obtain ⟨ht,dw⟩ := mem_filter.mp hd
          have dc : D.card = l.length := (mem_filter.mp ht).2.1
          have ne : (W \ D).Nonempty := card_pos.mp (by rw [card_sdiff dw]; omega)
          obtain ⟨b,hb⟩ := ne
          obtain ⟨bw,bd⟩ := mem_sdiff.mp hb
          refine mem_image.mpr ⟨b,bw,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
          · exact fun c hc => mem_erase.mpr ⟨fun e => bd (e ▸ hc),dw hc⟩
          · rw [card_erase_of_mem bw]; omega
        rw [← sum_filter,sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by unfold w; positivity)
        have c := (card_le_card inc).trans card_image_le
        rw [wc] at c
        exact_mod_cast c
      have total : lam/2 * (∑ D ∈ T, w D) ≤ ((l.length:ℝ)+1)*(∑ W ∈ S, w W) := by
        rw [mul_sum,mul_sum]
        apply le_trans (sum_le_sum step)
        rw [sum_comm]
        exact sum_le_sum count
      rw [List.length_cons,pow_succ,Nat.factorial_succ]
      push_cast
      calc
        _ ≤ ((l.length.factorial:ℝ)*(∑ D ∈ T, w D))*(lam/2) :=
          mul_le_mul_of_nonneg_right recBound (by positivity)
        _ = (l.length.factorial:ℝ)*(lam/2*(∑ D ∈ T, w D)) := by ring
        _ ≤ _ := by
          change _ ≤ _ * (∑ W ∈ S, w W)
          linarith only [mul_le_mul_of_nonneg_left total (Nat.cast_nonneg (α := ℝ) l.length.factorial)]
  obtain ⟨Q,sub,low,_,close⟩ := pool p root ∅
  have qm : lam/2 ≤ reciprocalMass Q := by
    simp only [card_empty,Nat.cast_zero,zero_mul,sub_zero] at low
    linarith
  refine ⟨Q,fun _ h => (mem_sdiff.mp (sub h)).1,fun q => F q L,?_,?_⟩
  · intro q hq
    obtain ⟨big,lt,near⟩ := close q hq
    refine ⟨big,lt,?_⟩
    intro D hd
    obtain ⟨dc,lim,prod,price⟩ := (mem_filter.mp hd).2
    refine ⟨?_,dc,lim,(Nat.mul_le_mul_right r (Nat.mul_le_mul lt.le prod)).trans fit,?_⟩
    · intro b hb
      obtain ⟨n,e⟩ := mem_erase.mp (inside q L D hd hb)
      exact mem_sdiff.mpr ⟨e,by simpa using n⟩
    · linarith only [over,price,rounding,(abs_le.mp near).1]
  · rw [pow_succ]
    apply le_trans (mul_le_mul_of_nonneg_left qm (pow_nonneg (by positivity) L.length))
    unfold reciprocalMass
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun q _ => ?_
    have h := mul_le_mul_of_nonneg_right (mass q L le_rfl rows) (by positivity : 0 ≤ 1/(q:ℝ))
    have eq : (∑ D ∈ F q L, 1/((q:ℝ)*((D.prod id:ℕ):ℝ))) =
        (∑ D ∈ F q L, w D)*(1/(q:ℝ)) := by
      rw [sum_mul]
      exact sum_congr rfl fun D _ => by simp [w,one_div,mul_inv_rev]
    rw [eq,← mul_assoc]
    exact h

theorem slow_second_maximum_banks (s M q r : ℕ) (E : Finset ℕ) (F : Finset (Finset ℕ))
    (pr : ∀ a ∈ E, Nat.Prime a) (qe : q ∈ E) (large : 4 ≤ r)
    (rare : reciprocalMass E ≤ 1/8)
    (data : ∀ D ∈ F, D ⊆ E \ {q} ∧ (∀ b ∈ D, b < r) ∧ q*D.prod id*r ≤ M) :
    let C := fun D : Finset ℕ => (window s M).filter fun b =>
      q*D.prod id ∣ b ∧ ((E.erase q).filter fun a => a < r ∧ a ∣ b) = D
    Set.PairwiseDisjoint (↑F : Set (Finset ℕ)) C ∧
    ∀ D ∈ F, (M:ℝ)/2 * (1/((q:ℝ)*((D.prod id:ℕ):ℝ))) ≤ (C D).card := by
  classical
  intro C
  constructor
  · intro D _ T _ ne
    exact disjoint_left.mpr fun b h k =>
      ne ((mem_filter.mp h).2.2.symm.trans (mem_filter.mp k).2.2)
  intro D hd
  obtain ⟨de,cut,fit⟩ := data D hd
  let d := q*D.prod id
  let H := (M:ℝ)/d
  let R := (E.erase q \ D).filter (fun a => a < r)
  let W := fun n : ℕ => (window s M).filter (fun b => n ∣ b)
  have dp : 0 < d := Nat.mul_pos (pr q qe).pos
    (prod_pos fun a ha => (pr a (mem_sdiff.mp (de ha)).1).pos)
  have dr : (0:ℝ) < d := by exact_mod_cast dp
  have hr : (r:ℝ) ≤ H := by
    apply (le_div_iff₀ dr).mpr
    rw [mul_comm]
    exact_mod_cast fit
  have four : 4 ≤ H := (show (4:ℝ) ≤ r by exact_mod_cast large).trans hr
  have rs : R ⊆ E := fun a ha => (mem_erase.mp (mem_sdiff.mp (mem_filter.mp ha).1).1).2
  have cop (a : ℕ) (ha : a ∈ R) : d.Coprime a := by
    have pa := pr a (rs ha)
    obtain ⟨aq,ad⟩ := mem_sdiff.mp (mem_filter.mp ha).1
    have aux (T : Finset ℕ) (ts : T ⊆ D) : ¬ a ∣ T.prod id := by
      induction T using Finset.induction_on with
      | empty => simpa using pa.not_dvd_one
      | @insert b T h ih =>
        rw [prod_insert h]
        intro div
        rcases pa.dvd_mul.mp div with ab|at'
        · have bd := ts (mem_insert_self b T)
          have eq : a = b := (Nat.prime_dvd_prime_iff_eq pa (pr b (mem_sdiff.mp (de bd)).1)).mp ab
          exact ad (eq.symm ▸ bd)
        · exact ih ((subset_insert _ _).trans ts) at'
    refine (pa.coprime_iff_not_dvd.mpr ?_).symm
    intro div
    rcases pa.dvd_mul.mp div with h|h
    · exact (mem_erase.mp aq).1 ((Nat.prime_dvd_prime_iff_eq pa (pr q qe)).mp h)
    · exact aux D (by exact fun _ h => h) h
  have sub : W d ⊆ C D ∪ R.biUnion (fun a => W (d*a)) := by
    intro b hb
    obtain ⟨bw,db⟩ := mem_filter.mp hb
    by_cases hit : ∃ a ∈ R, a ∣ b
    · obtain ⟨a,ha,ab⟩ := hit
      exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr
        ⟨bw,(cop a ha).mul_dvd_of_dvd_of_dvd db ab⟩⟩))
    refine mem_union.mpr (Or.inl (mem_filter.mpr ⟨bw,db,?_⟩))
    ext a
    constructor
    · intro h
      obtain ⟨ae,ar,ab⟩ := mem_filter.mp h
      exact Classical.byContradiction fun no => hit ⟨a,mem_filter.mpr ⟨mem_sdiff.mpr ⟨ae,no⟩,ar⟩,ab⟩
    · intro h
      obtain ⟨ae,an⟩ := mem_sdiff.mp (de h)
      have dv : a ∣ D.prod id := Finset.dvd_prod_of_mem id h
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨by simpa using an,ae⟩,cut a h,
        dv.trans ((dvd_mul_left _ q).trans db)⟩
  have each (a : ℕ) (ha : a ∈ R) : ((W (d*a)).card:ℝ) ≤ 2*H*(1/(a:ℝ)) := by
    have ap := (pr a (rs ha)).pos
    have ar : (0:ℝ) < a := by exact_mod_cast ap
    have al : (a:ℝ) ≤ H := (show (a:ℝ) ≤ r by exact_mod_cast (mem_filter.mp ha).2.le).trans hr
    have b := (countLevel_window_error s M (d*a) (Nat.mul_pos dp ap)).2
    have c : ((W (d*a)).card:ℝ) ≤ ((M/(d*a):ℕ):ℝ)+1 := by
      change (countLevel (window s M) (d*a):ℝ) ≤ _
      exact_mod_cast b
    have e : ((M/(d*a):ℕ):ℝ) ≤ H/a := by
      unfold H
      rw [div_div,← Nat.cast_mul]
      apply (le_div_iff₀ (by positivity)).mpr
      exact_mod_cast Nat.div_mul_le_self M (d*a)
    rw [← mul_div_assoc, mul_one]
    linarith [show 1 ≤ H/a from (one_le_div ar).mpr al,
      show 2*H/(a:ℝ) = 2*(H/a) by ring]
  have low : H ≤ ((W d).card:ℝ)+1 := by
    have a := (countLevel_window_error s M d dp).1
    have x : ((M/d:ℕ):ℝ) ≤ ((W d).card:ℝ) := by
      change _ ≤ (countLevel (window s M) d:ℝ)
      exact_mod_cast a
    apply le_trans _ (add_le_add x le_rfl)
    rw [show H = (M:ℝ)/d from rfl,div_le_iff₀ dr]
    exact_mod_cast (Nat.lt_mul_div_succ M dp).le.trans_eq (Nat.mul_comm _ _)
  have loss : ((W d).card:ℝ) ≤ (C D).card + 2*H*reciprocalMass R := by
    have c := (card_le_card sub).trans ((card_union_le _ _).trans
      (add_le_add le_rfl card_biUnion_le))
    apply le_trans (Nat.cast_le.mpr c)
    rw [Nat.cast_add,Nat.cast_sum,reciprocalMass,mul_sum]
    exact add_le_add le_rfl (sum_le_sum each)
  have small : reciprocalMass R ≤ 1/8 := by
    apply le_trans _ rare
    unfold reciprocalMass
    exact sum_le_sum_of_subset_of_nonneg rs (fun _ _ _ => by positivity)
  have eq : (M:ℝ)/2 * (1/((q:ℝ)*((D.prod id:ℕ):ℝ))) = H/2 := by
    unfold H d
    rw [Nat.cast_mul]
    ring
  rw [eq]
  linarith only [four,low,loss,mul_le_mul_of_nonneg_left small (by linarith : 0 ≤ H)]

theorem slow_regular_second_maximum (s M k : ℕ) (A : Finset ℕ) (z : ℕ → ℝ)
    (U P₀ κ t lam : ℝ) (mp : 0 < M) (up : 0 < U) (pp : 0 < P₀)
    (kp : 0 < κ) (tp : 0 < t) (lp : 0 < lam)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1)
    (bank : A ⊆ window 0 M) (half : 2*A.card ≤ M) (ne : A.Nonempty)
    (high : 2 ≤ (k:ℝ)*κ) (room : ((k:ℝ)+1)*(1/U) ≤ t)
    (tail : (3:ℝ)^(k+1)*t ≤ 1/2)
    (budget : (k.factorial:ℝ)*((A.card:ℝ)*(Real.exp 1*8+Real.log ((M:ℝ)/A.card))) +
      P₀^k + P₀^(k+1) < (M:ℝ)*t^k/2)
    (sparse : 2*t + (⌊1/κ^2⌋₊+1 : ℕ)*(lam+1/P₀) ≤ 1/8)
    (lossK : (k:ℝ)*(1/P₀) ≤ lam/2) (unit : lam/2 ≤ 1) (scale : t ≤ (lam/2)^2*κ^2)
    (small : 2*((k:ℝ)+1)*κ^2 ≤ 1)
    (good : 0 ≤ objective A (window s M) (cappedLoad (primesTo M)
      (fun p j => min (z p * (j:ℝ)) 1))) :
    let S := (primesTo M).filter (fun p : ℕ => U < (p:ℝ) ∧ κ < z p)
    ∃ E ⊆ S, reciprocalMass E < 2*t + (⌊1/κ^2⌋₊+1 : ℕ)*(lam+1/P₀) ∧
      ∀ (p r : ℕ) (L : List ℕ), p ∈ S \ E →
      (∀ a ∈ L, a ∈ S \ E ∧ a ≤ r) → 4 ≤ r → p*L.prod*r ≤ M →
      z p + (L.map z).sum ≤ 1+2*((k:ℝ)+1)*κ^2 := by
  classical
  intro S
  obtain ⟨E,es,rare,pools⟩ := slow_significant_prime_pools s M k A z U P₀ κ t lam
    mp up pp kp tp lp price bank half ne high room tail budget good
  refine ⟨E,es,rare,?_⟩
  intro p r J root src large sizeJ
  let σ := 2*((k:ℝ)+1)*κ^2
  have sp : 0 < σ := by unfold σ; positivity
  have su : σ ≤ 1 := small
  have roundK : ((k:ℝ)+1)*κ^2 ≤ σ/2 := by unfold σ; linarith
  have gapK : (k.factorial:ℝ)*((σ+2)*((A.card:ℝ)*(Real.exp 1*8+Real.log ((M:ℝ)/A.card)))) <
      σ*κ*((M:ℝ)/2)*(lam/2)^(k+1) := by
    have kn : 1 ≤ k := by
      by_contra! h
      have e : k = 0 := by omega
      norm_num [e] at high
    have ku : κ^2 ≤ 1 := by
      linarith only [small,sq_nonneg κ,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg κ)]
    have scaled : t^k ≤ (lam/2)^(k+1)*κ^2 := by
      apply le_trans (pow_le_pow_left₀ tp.le scale k)
      rw [mul_pow,← pow_mul]
      exact mul_le_mul (pow_le_pow_of_le_one (by positivity) unit (by omega))
        (by simpa using pow_le_pow_of_le_one (sq_nonneg κ) ku kn)
        (by positivity) (by positivity)
    have factor : (σ+2)*κ^2 ≤ σ*κ := by
      have h := mul_le_mul_of_nonneg_right high kp.le
      have b : 4*κ ≤ σ := by unfold σ; linarith only [h,sq_nonneg κ]
      linarith only [mul_le_mul_of_nonneg_right b kp.le,
        mul_le_mul_of_nonneg_right su (sq_nonneg κ),sq_nonneg κ]
    have cheap : (k.factorial:ℝ)*((A.card:ℝ)*(Real.exp 1*8+Real.log ((M:ℝ)/A.card))) <
        (M:ℝ)*t^k/2 := by
      linarith only [budget,pow_pos pp k,pow_pos pp (k+1)]
    calc
      _ = (σ+2)*((k.factorial:ℝ)*((A.card:ℝ)*(Real.exp 1*8+Real.log ((M:ℝ)/A.card)))) := by ring
      _ < (σ+2)*((M:ℝ)*t^k/2) := mul_lt_mul_of_pos_left cheap (by positivity)
      _ = ((σ+2)*((M:ℝ)/2))*t^k := by ring
      _ ≤ ((σ+2)*((M:ℝ)/2))*((lam/2)^(k+1)*κ^2) :=
        mul_le_mul_of_nonneg_left scaled (by positivity)
      _ = ((σ+2)*κ^2)*(((M:ℝ)/2)*(lam/2)^(k+1)) := by ring
      _ ≤ σ*κ*(((M:ℝ)/2)*(lam/2)^(k+1)) := mul_le_mul_of_nonneg_right factor (by positivity)
      _ = _ := by ring
  change z p + (J.map z).sum ≤ 1+σ
  apply le_of_not_gt
  intro bad
  have sig (a : ℕ) (ha : a ∈ S \ E) : κ < z a := (mem_filter.mp (mem_sdiff.mp ha).1).2.2
  have pos (a : ℕ) (ha : a ∈ S \ E) : 0 < a :=
    (show Nat.Prime a from (mem_filter.mp (mem_filter.mp (mem_sdiff.mp ha).1).1).2).pos
  have many (T : List ℕ) (ok : ∀ a ∈ T, a ∈ S \ E ∧ a ≤ r) :
      (T.length:ℝ)*κ ≤ (T.map z).sum := by
    induction T with
    | nil => simp
    | cons a t ih =>
      rw [List.length_cons,List.map_cons,List.sum_cons]
      push_cast
      linarith only [sig a (ok a (by simp)).1,ih (fun b hb => ok b (by simp [hb]))]
  have trimAll : ∀ T : List ℕ, (∀ a ∈ T, a ∈ S \ E ∧ a ≤ r) →
      p*T.prod*r ≤ M → 1+σ < z p + (T.map z).sum →
      ∃ L : List ℕ, (∀ a ∈ L, a ∈ S \ E ∧ a ≤ r) ∧ p*L.prod*r ≤ M ∧
        1+σ < z p + (L.map z).sum ∧ L.length ≤ k := by
    intro T
    induction T with
    | nil =>
      intro src₀ size₀ bad₀
      exact ⟨[],src₀,size₀,bad₀,Nat.zero_le _⟩
    | cons a t ih =>
      intro src sizeJ bad
      by_cases short : (a::t).length ≤ k
      · exact ⟨a::t,src,sizeJ,bad,short⟩
      have tk : k ≤ t.length := by simp only [List.length_cons] at short; omega
      have ok : ∀ b ∈ t, b ∈ S \ E ∧ b ≤ r := fun b hb => src b (by simp [hb])
      have fits : p*t.prod*r ≤ M := by
        rw [List.prod_cons] at sizeJ
        have h : t.prod ≤ a*t.prod := by
          simpa using Nat.mul_le_mul_right t.prod (show 1 ≤ a from pos a (src a (by simp)).1)
        exact (Nat.mul_le_mul_right r (Nat.mul_le_mul_left p h)).trans sizeJ
      have big : 1+σ < z p + (t.map z).sum := by
        linarith only [su,high,many t ok,sig p root,kp,
          mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ t.length by exact_mod_cast tk) kp.le]
      exact ih ok fits big
  obtain ⟨L,rows,fit,over,len⟩ := trimAll J src sizeJ bad
  have lc : (L.length:ℝ) ≤ k := by exact_mod_cast len
  have loss := (mul_le_mul_of_nonneg_right lc (one_div_pos.mpr pp).le).trans lossK
  have rounding : ((L.length:ℝ)+1)*κ^2 ≤ σ/2 :=
    (mul_le_mul_of_nonneg_right (add_le_add lc le_rfl) (sq_nonneg κ)).trans roundK
  obtain ⟨Q,qe,F,data,mass⟩ := slow_second_maximum_replacements (S \ E) E z κ lam P₀ σ
    M p r L lp pp root rows (fun a ha => (pools a ha).2) loss fit rounding over
  have ep : E ⊆ primesTo M := fun _ h => (mem_filter.mp (es h)).1
  have pr : ∀ a ∈ primesTo M, a.Prime := fun _ h => (mem_filter.mp h).2
  let C := fun (q : ℕ) (D : Finset ℕ) => (window s M).filter fun b =>
    q*D.prod id ∣ b ∧ ((E.erase q).filter fun a => a < r ∧ a ∣ b) = D
  let B := fun q => (F q).biUnion (C q)
  have lower (q : ℕ) (hq : q ∈ Q) :
      (M:ℝ)/2 * (∑ D ∈ F q, 1/((q:ℝ)*((D.prod id:ℕ):ℝ))) ≤ (B q).card := by
    obtain ⟨dis,cnt⟩ := slow_second_maximum_banks s M q r E (F q)
      (fun a ha => pr a (ep ha)) (qe hq) large (rare.le.trans sparse) (by
        intro D hd
        obtain ⟨de,_,lim,ok,_⟩ := (data q hq).2.2 D hd
        exact ⟨de,fun b hb => (lim b hb).2,ok⟩)
    unfold B
    rw [card_biUnion dis,Nat.cast_sum,mul_sum]
    exact sum_le_sum cnt
  let Z := cappedLoad (primesTo M) (fun p j => min (z p * (j:ℝ)) 1)
  have loadBound (b : ℕ) (hb : b ∈ window s M) (T : Finset ℕ)
      (te : T ⊆ E) (dv : ∀ a ∈ T, a ∣ b) : T.sum z ≤ Z b := by
    have bp : 0 < b := lt_of_le_of_lt (Nat.zero_le s) (mem_Ioc.mp hb).1
    calc
      _ ≤ ∑ a ∈ T, min (z a * (b.factorization a:ℝ)) 1 := by
        apply sum_le_sum
        intro a ha
        have h := ep (te ha)
        have v : 1 ≤ b.factorization a :=
          ((pr a h).pow_dvd_iff_le_factorization bp.ne').mp (by simpa using dv a ha)
        exact le_min (le_mul_of_one_le_right (price a h).1 (by exact_mod_cast v)) (price a h).2
      _ ≤ Z b := by
        unfold Z cappedLoad
        apply sum_le_sum_of_subset_of_nonneg (te.trans ep)
        exact fun a h _ => le_min (mul_nonneg (price a h).1 (Nat.cast_nonneg _)) zero_le_one
  have point (b : ℕ) (hb : b ∈ window s M) :
      σ*κ*(∑ q ∈ Q, if b ∈ B q then (1:ℝ) else 0) ≤ (σ+2)*max (Z b-1) 0 := by
    let T := Q.filter (fun q => b ∈ B q)
    have te : T ⊆ E := (filter_subset _ _).trans qe
    have dv : ∀ q ∈ T, q ∣ b := by
      intro q hq
      obtain ⟨D,_,h⟩ := mem_biUnion.mp (mem_filter.mp hq).2
      exact (dvd_mul_right q (D.prod id)).trans (mem_filter.mp h).2.1
    rw [sum_boole]
    change σ*κ*(T.card:ℝ) ≤ _
    by_cases empty : T = ∅
    · rw [empty,card_empty,Nat.cast_zero,mul_zero]
      exact mul_nonneg (by positivity) (le_max_right _ _)
    obtain ⟨q,hq⟩ := nonempty_iff_ne_empty.mpr empty
    obtain ⟨qq,hbq⟩ := mem_filter.mp hq
    obtain ⟨D,hd,h⟩ := mem_biUnion.mp hbq
    obtain ⟨de,_,_,_,sat⟩ := (data q qq).2.2 D hd
    have no : q ∉ D := fun h => (mem_sdiff.mp (de h)).2 (mem_singleton_self _)
    have pay := loadBound b hb (insert q D)
      (insert_subset (qe qq) (fun _ h => (mem_sdiff.mp (de h)).1)) (by
        intro a ha
        rcases mem_insert.mp ha with e|ad
        · subst a; exact dv q hq
        have dd : a ∣ D.prod id := Finset.dvd_prod_of_mem id ad
        exact dd.trans ((dvd_mul_left _ q).trans (mem_filter.mp h).2.1))
    rw [sum_insert no] at pay
    have roots : κ*T.card ≤ Z b := by
      apply le_trans _ (loadBound b hb T te dv)
      calc
        _ = ∑ _a ∈ T, κ := by rw [sum_const,nsmul_eq_mul,mul_comm]
        _ ≤ _ := sum_le_sum fun a ha => (mem_filter.mp (es (te ha))).2.2.le
    have eq : max (Z b-1) 0 = Z b-1 := max_eq_left (by linarith)
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_left roots sp.le,pay,sat]
  have sub (q : ℕ) : B q ⊆ window s M := by
    intro b hb
    obtain ⟨D,_,h⟩ := mem_biUnion.mp hb
    exact (mem_filter.mp h).1
  have paid := sum_le_sum point
  rw [← mul_sum,← mul_sum,sum_comm] at paid
  have eq (q : ℕ) : (∑ b ∈ window s M, if b ∈ B q then (1:ℝ) else 0) = (B q).card := by
    rw [sum_boole,show (window s M).filter (fun b => b ∈ B q) = B q by
      ext b
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨sub q h,h⟩⟩]
  simp_rw [eq] at paid
  have size : (primesTo M).card ≤ M := by
    have inc : primesTo M ⊆ Icc 1 M := by
      intro p hp
      exact mem_Icc.mpr ⟨(pr p hp).pos,Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)⟩
    simpa using card_le_card inc
  have ent := slow_entropy_penalty_budget M M s A (primesTo M)
    (fun p j => min (z p * (j:ℝ)) 1) mp le_rfl pr size (by intro p _; simp)
    (by
      intro p hp i j ij
      exact min_le_min (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ij) (price p hp).1) le_rfl)
    (fun _ _ _ => min_le_right _ _) bank half ne good
  change (∑ b ∈ window s M, max (Z b-1) 0) ≤ _ at ent
  have boxes := sum_le_sum lower
  rw [← mul_sum] at boxes
  have bound := (mul_le_mul_of_nonneg_left boxes (mul_pos sp kp).le).trans
    (paid.trans (mul_le_mul_of_nonneg_left ent (by positivity)))
  have fn : (L.length.factorial:ℝ) ≤ k.factorial := by
    exact_mod_cast Nat.factorial_le len
  have pn : (lam/2)^(k+1) ≤ (lam/2)^(L.length+1) :=
    pow_le_pow_of_le_one (by positivity) unit (Nat.succ_le_succ len)
  have nn := le_trans (sum_nonneg (fun b _ => le_max_right (Z b-1) (0:ℝ))) ent
  have gap := lt_of_le_of_lt (mul_le_mul_of_nonneg_right fn
    (mul_nonneg (by positivity : 0 ≤ σ+2) nn)) (gapK.trans_le
      (mul_le_mul_of_nonneg_left pn (by positivity)))
  refine (not_lt_of_ge ?_) gap
  calc
    _ ≤ σ*κ*((M:ℝ)/2)*((L.length.factorial:ℝ) *
          ∑ q ∈ Q, ∑ D ∈ F q, 1/((q:ℝ)*((D.prod id:ℕ):ℝ))) :=
      mul_le_mul_of_nonneg_left mass (by positivity)
    _ = (L.length.factorial:ℝ)*(σ*κ*((M:ℝ)/2 *
          ∑ q ∈ Q, ∑ D ∈ F q, 1/((q:ℝ)*((D.prod id:ℕ):ℝ)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)


/-- Uniform parameter budgets for the second-maximum argument, §§3–4.
The independent variable x is log (1+t); L is allowed to vary over the
entire original range t ≤ 2 log L.  No lower bound on the rate of t is used. -/
theorem slow_eventual_parameter_budgets :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ L : ℝ, 0 < L →
      Real.exp x-1 ≤ 2*Real.log L →
      let B := Real.exp x
      let t := B-1
      let κ := 1/x^2
      let k := ⌈2*x^2⌉₊
      let U := Real.exp (L/B^3)
      let P₀ := Real.exp (L*κ/4)
      let lam := 1/B
      let a := Real.exp (-t/(4*(k:ℝ)))
      let M := Real.exp L
      let n := M*Real.exp (-t)
      2 ≤ (k:ℝ)*κ ∧
      ((k:ℝ)+1)*(1/U) ≤ a ∧
      (3:ℝ)^(k+1)*a ≤ 1/2 ∧
      (k.factorial:ℝ)*(n*(Real.exp 1*8+t))+P₀^k+P₀^(k+1) < M*a^k/2 ∧
      2*a+(⌊1/κ^2⌋₊+1 : ℕ)*(lam+1/P₀) ≤ 1/8 ∧
      (k:ℝ)*(1/P₀) ≤ lam/2 ∧ lam/2 ≤ 1 ∧
      a ≤ (lam/2)^2*κ^2 ∧ 2*((k:ℝ)+1)*κ^2 ≤ 1 ∧
      Real.exp (200*x*(L/B^3)) < P₀ := by
  have grow : ∀ᶠ x : ℝ in Filter.atTop, (10000:ℝ) ≤ Real.exp x / x ^ (6:ℝ) :=
    (Real.tendsto_exp_div_rpow_atTop 6).eventually
      (Filter.eventually_ge_atTop (10000:ℝ))
  filter_upwards [grow, Filter.eventually_ge_atTop (10:ℝ)] with x hx x10
  intro L Lp range B t κ k U P₀ lam a M n
  have xp : 0 < x := by linarith
  have x2 : 1 ≤ x^2 := by nlinarith only [mul_nonneg (show 0 ≤ x-1 by linarith) (show 0 ≤ x+1 by linarith)]
  have x4 : x^2 ≤ x^4 := by nlinarith only [x2,sq_nonneg (x^2-1)]
  have x6 : x^4 ≤ x^6 := by nlinarith [mul_nonneg (sub_nonneg.mpr x2) (sq_nonneg (x^2))]
  have xx : x ≤ x^2 := by nlinarith only [mul_nonneg (show 0 ≤ x-1 by linarith) xp.le]
  have Bp : 0 < B := Real.exp_pos _
  have Bbig : 10000*x^6 ≤ B := by
    rw [show (6:ℝ) = (6:ℕ) by norm_num, Real.rpow_natCast] at hx
    exact (le_div_iff₀ (by positivity)).mp hx
  have tbig : 1000*x^4 ≤ t := by
    change 1000*x^4 ≤ B-1
    nlinarith only [Bbig,x6,x4,x2]
  have B100 : 100 ≤ B := by
    change 1000*x^4 ≤ B-1 at tbig
    nlinarith only [tbig,x4,x2]
  have tp : 0 < t := by linarith
  have kp : 0 < (k:ℝ) := by
    have h : 2*x^2 ≤ (k:ℝ) := Nat.le_ceil _
    nlinarith only [h,x2]
  have klo : 2*x^2 ≤ (k:ℝ) := Nat.le_ceil _
  have khi : (k:ℝ)+1 ≤ 3*x^2 := by
    have h : (k:ℝ) < 2*x^2+1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith [show 4 ≤ x^2 by nlinarith]
  have high : 2 ≤ (k:ℝ)*κ := by
    change 2 ≤ (k:ℝ)*(1/x^2)
    rw [mul_one_div]
    exact (le_div_iff₀ (by positivity)).mpr klo
  have Lbig : B^8 ≤ L := by
    have h : 8*x ≤ Real.log L := by
      change t ≤ 2*Real.log L at range
      nlinarith only [range,tbig,x4,xx,x2]
    calc
      B^8 = Real.exp (8*x) := by dsimp [B]; rw [← Real.exp_nat_mul]; norm_num
      _ ≤ L := by rw [← Real.exp_log Lp]; exact Real.exp_le_exp.mpr h
  have Btwo : 2*B ≤ B^2 := by nlinarith only [mul_nonneg (show 0 ≤ B-2 by linarith) Bp.le]
  have BL : B ≤ L := by
    have h : B ≤ B^8 := by
      calc
        B = B^1 := by ring
        _ ≤ B^8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact h.trans Lbig
  have Lstrong : B^2 ≤ L/B^3 := by
    apply (le_div_iff₀ (by positivity)).2
    calc
      B^2*B^3 = B^5 := by ring
      _ ≤ B^8 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ L := Lbig
  have Pexp : 2*x ≤ L*κ/4 := by
    have h : 8*x^3 ≤ L := by
      have hb : 8*x^3 ≤ B := by
        have h3 : x^3 ≤ x^4 := by nlinarith [mul_nonneg (sub_nonneg.mpr (show 1 ≤ x by linarith)) (show 0 ≤ x^3 by positivity)]
        change 1000*x^4 ≤ B-1 at tbig
        nlinarith only [h3,tbig,x4,x2]
      exact hb.trans BL
    change 2*x ≤ L*(1/x^2)/4
    rw [mul_one_div, div_div]
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [h]
  have Pbig : B^2 ≤ P₀ := by
    calc
      B^2 = Real.exp (2*x) := by dsimp [B]; rw [← Real.exp_nat_mul]; norm_num
      _ ≤ P₀ := Real.exp_le_exp.mpr Pexp
  have Pp : 0 < P₀ := Real.exp_pos _
  have Up : 0 < U := Real.exp_pos _
  have ap : 0 < a := Real.exp_pos _
  have Mp : 0 < M := Real.exp_pos _
  have lampos : 0 < lam := by positivity
  have aExp : 100*x^2 ≤ t/(4*(k:ℝ)) := by
    apply (le_div_iff₀ (by positivity)).2
    have h := mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ 3*x^2 by linarith) (show 0 ≤ 400*x^2 by positivity)
    -- The stronger growth bound gives ample room for the exponent.
    have tt : 2000*x^4 ≤ t := by
      change 2000*x^4 ≤ B-1
      nlinarith only [Bbig,x6,x4,x2]
    nlinarith only [h,tt,sq_nonneg (x^2)]
  have aSmall : a ≤ Real.exp (- (6*x+2)) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [aExp,xx,x2,x10]
  have aLam : a ≤ lam := by
    calc
      a ≤ Real.exp (- (6*x+2)) := aSmall
      _ ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
      _ = lam := by dsimp [lam,B]; rw [Real.exp_neg]; rfl
  have invP : 1/P₀ ≤ 1/B := by
    apply one_div_le_one_div_of_le Bp
    exact (show B ≤ B^2 by linarith only [Btwo,Bp]).trans Pbig
  have room : ((k:ℝ)+1)*(1/U) ≤ a := by
    have h₁ : (k:ℝ)+1 ≤ Real.exp ((k:ℝ)+1) := by linarith [Real.add_one_le_exp ((k:ℝ)+1)]
    have h₂ : (k:ℝ)+1+t/(4*(k:ℝ)) ≤ L/B^3 := by
      have kt : 1 ≤ (k:ℝ) := by nlinarith only [klo,x2]
      have ht : t/(4*(k:ℝ)) ≤ t := by
        apply (div_le_iff₀ (by positivity)).2
        nlinarith only [mul_nonneg tp.le (sub_nonneg.mpr kt)]
      have kb : (k:ℝ)+1 ≤ B := by
        change 1000*x^4 ≤ B-1 at tbig
        nlinarith only [khi,tbig,x4,x2]
      have htB : t ≤ B := by change B-1 ≤ B; linarith
      linarith only [ht,kb,htB,Lstrong,Btwo]
    calc
      _ ≤ Real.exp ((k:ℝ)+1)*(1/U) := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = Real.exp ((k:ℝ)+1-L/B^3) := by
        dsimp [U]; rw [one_div, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
      _ ≤ a := Real.exp_le_exp.mpr (by linarith)
  have tail : (3:ℝ)^(k+1)*a ≤ 1/2 := by
    have h₁ : (3:ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3:ℝ)]
    calc
      _ ≤ (Real.exp 3)^(k+1)*a :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h₁ _) ap.le
      _ = Real.exp (3*((k:ℝ)+1)-t/(4*(k:ℝ))) := by
        dsimp [a]; rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by nlinarith only [aExp,khi,x2])
      _ ≤ 1/2 := by
        rw [Real.exp_neg]
        change 1/Real.exp 1 ≤ 1/(2:ℝ)
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)])
  have fact : (k.factorial:ℝ) ≤ Real.exp ((k:ℝ)^2) := by
    have h : (k.factorial:ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
    calc
      _ ≤ (k:ℝ)^k := h
      _ ≤ (Real.exp (k:ℝ))^k :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (k:ℝ)]) _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have source : (k.factorial:ℝ)*(n*(Real.exp 1*8+t)) ≤ M*Real.exp (-t/2) := by
    have e1 : Real.exp 1 ≤ B := Real.exp_le_exp.mpr (by linarith)
    have hcost : Real.exp 1*8+t ≤ B^2 := by
      have htB : t ≤ B := by change B-1 ≤ B; linarith
      nlinarith only [e1,htB, mul_nonneg (show 0 ≤ B-10 by linarith) Bp.le]
    have hcost' : Real.exp 1*8+t ≤ Real.exp (2*x) := by
      calc
        _ ≤ B^2 := hcost
        _ = _ := by dsimp [B]; rw [← Real.exp_nat_mul]; norm_num
    have ksq : (k:ℝ)^2 ≤ 9*x^4 := by
      nlinarith only [mul_nonneg (show 0 ≤ 3*x^2-(k:ℝ) by linarith) (show 0 ≤ 3*x^2+(k:ℝ) by positivity)]
    calc
      _ ≤ Real.exp ((k:ℝ)^2)*(n*Real.exp (2*x)) := by
        apply mul_le_mul fact (mul_le_mul_of_nonneg_left hcost' (by positivity)) (by positivity) (by positivity)
      _ = M*Real.exp ((k:ℝ)^2-t+2*x) := by
        change Real.exp ((k:ℝ)^2)*(M*Real.exp (-t)*Real.exp (2*x)) = _
        rw [show (k:ℝ)^2-t+2*x = (k:ℝ)^2+(-t)+2*x by ring, Real.exp_add, Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [ksq,tbig,x4,xx])) Mp.le
  have floorTerm (j : ℕ) (hj : (j:ℝ) ≤ 3*x^2) : P₀^j ≤ M*Real.exp (-t/2) := by
    have h : (j:ℝ)*(L*κ/4) ≤ 3*L/4 := by
      change (j:ℝ)*(L*(1/x^2)/4) ≤ 3*L/4
      have h' := mul_le_mul_of_nonneg_right hj (show 0 ≤ L by positivity)
      rw [mul_one_div, div_div, ← mul_div_assoc]
      apply (div_le_div_iff₀ (show 0 < x^2*4 by positivity) (by norm_num : (0:ℝ) < 4)).2
      nlinarith only [h']
    have hL : 2*t ≤ L := by
      have hh : B^2 ≤ L := (pow_le_pow_right₀ (by linarith : 1 ≤ B) (by norm_num : (2:ℕ) ≤ 8)).trans Lbig
      change 2*(B-1) ≤ L
      linarith only [hh,Btwo]
    calc
      _ = Real.exp ((j:ℝ)*(L*κ/4)) := by dsimp [P₀]; rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (L-t/2) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by dsimp [M]; rw [← Real.exp_add]; congr 1; ring
  have aPower : a^k = Real.exp (-t/4) := by
    dsimp [a]; rw [← Real.exp_nat_mul]; congr 1; field_simp [ne_of_gt kp] <;> ring
  have budget : (k.factorial:ℝ)*(n*(Real.exp 1*8+t))+P₀^k+P₀^(k+1) < M*a^k/2 := by
    have j₁ := floorTerm k (by linarith)
    have j₂ := floorTerm (k+1) (by push_cast; exact khi)
    have h : 6*Real.exp (-t/2) < Real.exp (-t/4) := by
      have h₁ : 6 < Real.exp (t/4) := by nlinarith only [Real.add_one_le_exp (t/4),tbig,x4,x2]
      calc
        _ < Real.exp (t/4)*Real.exp (-t/2) := mul_lt_mul_of_pos_right h₁ (Real.exp_pos _)
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    rw [aPower]
    linarith only [source,j₁,j₂,mul_lt_mul_of_pos_left h Mp]
  have floorκ : (⌊1/κ^2⌋₊:ℝ) ≤ x^4 := by
    apply (Nat.floor_le (by positivity : 0 ≤ 1/κ^2)).trans
    have eq : 1/κ^2 = x^4 := by dsimp [κ]; field_simp [ne_of_gt xp] <;> ring
    exact eq.le
  have sparse : 2*a+(⌊1/κ^2⌋₊+1 : ℕ)*(lam+1/P₀) ≤ 1/8 := by
    have h := mul_le_mul (show (⌊1/κ^2⌋₊:ℝ)+1 ≤ x^4+1 by linarith)
      (show lam+1/P₀ ≤ 2/B by dsimp [lam]; linarith only [invP]) (by positivity) (by positivity)
    push_cast
    have hh : 2/B+(x^4+1)*(2/B) ≤ 1/8 := by
      calc
        _ = (2+2*(x^4+1))/B := by ring
        _ ≤ 1/8 := (div_le_iff₀ Bp).2 (by nlinarith only [Bbig,x6,x4,x2])
    linarith only [h,hh,aLam]
  have loss : (k:ℝ)*(1/P₀) ≤ lam/2 := by
    have h := one_div_le_one_div_of_le (show 0 < B^2 by positivity) Pbig
    calc
      _ ≤ (k:ℝ)*(1/B^2) := mul_le_mul_of_nonneg_left h kp.le
      _ ≤ lam/2 := by
        change (k:ℝ)*(1/B^2) ≤ (1/B)/2
        rw [mul_one_div, div_div]
        apply (div_le_div_iff₀ (show 0 < B^2 by positivity) (show 0 < B*2 by positivity)).2
        have hkB : 2*(k:ℝ) ≤ B := by nlinarith only [khi,Bbig,x6,x4,x2]
        nlinarith only [mul_le_mul_of_nonneg_right hkB Bp.le]
  have unit : lam/2 ≤ 1 := by
    change (1/B)/2 ≤ 1
    rw [div_div]
    apply (div_le_iff₀ (show 0 < B*2 by positivity)).2
    linarith
  have scale : a ≤ (lam/2)^2*κ^2 := by
    have ex : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have ex4 : x^4 ≤ B^4 := pow_le_pow_left₀ xp.le ex _
    have c : 4 ≤ Real.exp 2 := by
      have h : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 2
      rw [← Real.exp_nat_mul] at hh
      norm_num at hh ⊢
      simpa using hh
    have den : 4*B^2*x^4 ≤ Real.exp (6*x+2) := by
      calc
        _ ≤ Real.exp 2*B^2*B^4 := by gcongr
        _ = _ := by dsimp [B]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; norm_num; ring
    calc
      a ≤ Real.exp (-(6*x+2)) := aSmall
      _ ≤ 1/(4*B^2*x^4) := by
        rw [Real.exp_neg]
        change 1/Real.exp (6*x+2) ≤ 1/(4*B^2*x^4)
        exact one_div_le_one_div_of_le (by positivity) den
      _ = (lam/2)^2*κ^2 := by dsimp [lam,κ]; field_simp [ne_of_gt Bp,ne_of_gt xp] <;> ring
  have small : 2*((k:ℝ)+1)*κ^2 ≤ 1 := by
    change 2*((k:ℝ)+1)*(1/x^2)^2 ≤ 1
    have xx6 : 6*x^2 ≤ x^4 := by
      nlinarith [mul_nonneg (show 0 ≤ x^2-6 by nlinarith) (sq_nonneg x)]
    rw [div_pow, one_pow, mul_one_div]
    apply (div_le_iff₀ (show 0 < (x^2)^2 by positivity)).2
    nlinarith only [khi,xx6]
  have Hfit : Real.exp (200*x*(L/B^3)) < P₀ := by
    apply Real.exp_lt_exp.mpr
    change 200*x*(L/B^3) < L*(1/x^2)/4
    have h : 800*x^3 < B^3 := by
      have hh : x^3 ≤ x^4 := by nlinarith [mul_nonneg (sub_nonneg.mpr (show 1 ≤ x by linarith)) (show 0 ≤ x^3 by positivity)]
      have hb : 800*x^3 < B := by nlinarith only [Bbig,x6,x4,hh,x2]
      exact hb.trans_le (show B ≤ B^3 by nlinarith [mul_nonneg (sub_nonneg.mpr (show 1 ≤ B by linarith)) (sq_nonneg B)])
    have h' := mul_lt_mul_of_pos_right h Lp
    rw [mul_one_div, div_div, ← mul_div_assoc]
    apply (div_lt_div_iff₀ (show 0 < B^3 by positivity) (show 0 < x^2*4 by positivity)).2
    nlinarith only [h']
  exact ⟨high,room,tail,budget,sparse,loss,unit,scale,small,Hfit⟩

end
end Erdos708
