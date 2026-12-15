import Erdos708.AnalyticFiniteInputs

namespace Erdos708
open Finset
noncomputable section

/-- §6: replace actual ordered short common-root intersections by
coprime quotient windows, then apply the ordered reciprocal estimate. -/
theorem slow_actual_ordered_short_banks (s M h U p : ℕ) (P F : Finset ℕ)
    (T L r : ℝ) (hp : 0 < h) (pp : p.Prime) (pu : U < p) (hu : 2 ≤ U)
    (rp : 0 < r) (room : 3 ≤ L/(26*r))
    (sqT : T^2 = (M:ℝ)/(h*p:ℕ))
    (scale : Real.exp (L/13)*(U:ℝ) ≤ T)
    (pr : ∀ q ∈ P, q.Prime)
    (us : ∀ u ∈ F, 0 < u ∧ (u:ℝ) ≤ T)
    (rough : ∀ u ∈ F, ∀ q : ℕ, q.Prime → q ∣ u → U < q)
    (fac : ∀ u ∈ F, ∃ D : Finset ℕ, D ⊆ P ∧ (D.card:ℝ) ≤ r ∧ D.prod id=u) :
    let V := fun (u : ℕ) => F.filter (fun (v : ℕ) => u ≤ v ∧ T^2*(u.gcd v:ℝ)/u/v < U)
    let banks := fun u : ℕ => (window s M).filter (fun b =>
      h*(p*u) ∣ b ∧ ∀ q ∈ primesTo U, ¬q ∣ b/h)
    let K := 14/(L/(26*r))*Real.exp (reciprocalMass P)
    (∑ u ∈ F, ∑ v ∈ V u, ((banks u ∩ banks v).card:ℝ)) ≤
      (∑ u ∈ F, 144*(T^2/u))*(K*(1+1/Real.log 2)) := by
  classical
  intro V banks K
  let z := fun u v : ℕ => (s:ℝ)/(h*(p*(u*v)):ℕ)
  have ul : (0:ℝ) < U := by positivity
  have lp : 0 < L := by
    have rr : 0 < 26*r := by positivity
    have b := (le_div_iff₀ rr).mp room
    nlinarith
  have ar (u : ℕ) (uf : u ∈ F) (v : ℕ) (vf : v ∈ V u) :
      u.Coprime v ∧ Real.exp (L/13) ≤ (v:ℝ) ∧ T^2/u/v ≤ U := by
    obtain ⟨hv,ord,short⟩ := mem_filter.mp vf
    exact slow_short_pair_arithmetic u v T U L (us u uf).1 (us v hv).1
      (us u uf).2 (us v hv).2 ul scale
      (fun q qp qd => by exact_mod_cast rough u uf q qp qd) short
  have windowEq (u : ℕ) (uf : u ∈ F) (v : ℕ) (vf : v ∈ V u) :
      ((banks u ∩ banks v).card:ℝ) =
        ((siftRows (Ioc ⌊z u v⌋₊ ⌊z u v+T^2/u/v⌋₊) (primesTo U)).card:ℝ) := by
    have vv := (mem_filter.mp vf).1
    have up := (us u uf).1
    have vp := (us v vv).1
    have cop := (ar u uf v vf).1
    have lc : u.lcm v=u*v := by
      have eq := Nat.gcd_mul_lcm u v
      change u.gcd v=1 at cop
      rw [cop,one_mul] at eq
      exact eq
    have inter : banks u ∩ banks v =
        (window s M).filter (fun b => h*(p*(u*v)) ∣ b ∧
          ∀ q ∈ primesTo U, ¬q ∣ b/h) := by
      ext b
      simp only [banks,mem_filter,mem_inter]
      rw [← lc,← Nat.lcm_mul_left,← Nat.lcm_mul_left,Nat.lcm_dvd_iff]
      tauto
    have free (q : ℕ) (hq : q ∈ primesTo U) : ¬q ∣ p*(u*v) := by
      have qp := (mem_filter.mp hq).2
      have qu : q ≤ U := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hq).1)
      intro d
      rcases qp.dvd_mul.mp d with dq|dq
      · have eq := (Nat.prime_dvd_prime_iff_eq qp pp).mp dq
        omega
      · rcases qp.dvd_mul.mp dq with dq|dq
        · exact (not_lt_of_ge qu) (rough u uf q qp dq)
        · exact (not_lt_of_ge qu) (rough v vv q qp dq)
    have dpos : 0 < p*(u*v) := Nat.mul_pos pp.pos (Nat.mul_pos up vp)
    have quo := anchor_exact_profile_quotient s M h (p*(u*v)) (primesTo U) hp dpos
      (fun q hq => (mem_filter.mp hq).2) free
    have len : T^2/u/v = (M:ℝ)/(h*(p*(u*v)):ℕ) := by
      rw [sqT]
      push_cast
      simp only [div_div,mul_assoc]
    rw [inter,quo]
    dsimp [z]
    rw [len,← add_div,← Nat.cast_add,Nat.floor_div_eq_div,Nat.floor_div_eq_div]
  have bd := slow_ordered_quotient_windows P F V T (U:ℝ) L r z
    (by exact_mod_cast hu) rp room pr us
    (fun u uf v vf => ⟨(mem_filter.mp vf).2.1,(us v (mem_filter.mp vf).1).2⟩)
    (fun u uf v vf => (ar u uf v vf).2.1)
    (by
      intro u uf v vf
      obtain ⟨D,ds,dc,de⟩ := fac v (mem_filter.mp vf).1
      have ne : D.Nonempty := by
        by_contra! empty
        have eq : D=∅ := not_nonempty_iff_eq_empty.mp empty
        have v1 : v=1 := by simpa [eq] using de.symm
        have big := (ar u uf v vf).2.1
        rw [v1,Nat.cast_one] at big
        have e := Real.exp_lt_exp.mpr (show 0 < L/13 by positivity)
        rw [Real.exp_zero] at e
        exact (not_lt_of_ge big) e
      exact ⟨D,ds,ne,dc,de⟩)
    (by intros; dsimp [z]; positivity)
    (fun u uf v vf => (ar u uf v vf).2.2)
  calc
    _ = ∑ u ∈ F, ∑ v ∈ V u,
        ((siftRows (Ioc ⌊z u v⌋₊ ⌊z u v+T^2/u/v⌋₊) (primesTo U)).card:ℝ) := by
      apply sum_congr rfl
      intro u uf
      exact sum_congr rfl (fun v vf => windowEq u uf v vf)
    _ ≤ _ := by simpa only [Nat.floor_natCast,K,reciprocalMass] using bd

end
end Erdos708
