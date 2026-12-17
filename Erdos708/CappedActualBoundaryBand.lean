import Erdos708.CappedActualShortBanks

namespace Erdos708
open Finset Real
noncomputable section

/-- §7 short-bank aggregation: mark a sufficiently large full atom
in each product from one dyadic band. The reciprocal cost of all
complements is exponential in the actual pool mass, regardless of
whether the entire pool has repeated prime bases. -/
theorem capped_actual_dyadic_marked_atom_mass
    (P : Finset (ℕ×ℕ)) (F : Finset (Finset (ℕ×ℕ))) (Z : ℕ) (X : ℝ)
    (z : 1<Z) (xp : 0<X) (prime : ∀ u ∈ P, u.1.Prime ∧ 0<u.2)
    (data : ∀ D ∈ F, D⊆P ∧ X≤(D.prod cappedActualAtomValue:ℕ) ∧
      ((D.prod cappedActualAtomValue:ℕ):ℝ)≤2*X ∧ ∃ u∈D, Z≤cappedActualAtomValue u) :
    let K := 6+2*log 4+16/log 2
    let μ := ∑ u ∈ P, (1:ℝ)/(cappedActualAtomValue u:ℕ)
    (∑ D ∈ F, (1:ℝ)/(D.prod cappedActualAtomValue:ℕ)) ≤
      (2*K/log Z)*exp μ := by
  classical
  intro K μ
  let v := cappedActualAtomValue
  let mark : Finset (ℕ×ℕ) → ℕ×ℕ := fun D =>
    if h : D∈F then Classical.choose (data D h).2.2.2 else (0,0)
  have pick (D : Finset (ℕ×ℕ)) (h : D∈F) : mark D∈D ∧ Z≤v (mark D) := by
    simpa only [mark,dif_pos h] using Classical.choose_spec (data D h).2.2.2
  let d (E : Finset (ℕ×ℕ)) : ℝ := ↑(E.prod v)
  let T (E : Finset (ℕ×ℕ)) := P.filter (fun u => Z≤v u ∧ X≤d E*v u ∧ d E*v u≤2*X)
  let W := P.powerset.sigma T
  let split (D : Finset (ℕ×ℕ)) : Σ _ : Finset (ℕ×ℕ), ℕ×ℕ := ⟨D.erase (mark D),mark D⟩
  let wt (w : Σ _ : Finset (ℕ×ℕ), ℕ×ℕ) : ℝ := (1/d w.1)*(1/(v w.2:ℕ))
  have vp (u : ℕ×ℕ) (h : u∈P) : 0<v u := pow_pos (prime u h).1.pos _
  have K0 : 0≤K := by
    have l2 : 0<log (2:ℝ) := log_pos (by norm_num)
    have l4 : 0<log (4:ℝ) := log_pos (by norm_num)
    dsimp [K]
    positivity
  have zl : 0<log (Z:ℝ) := log_pos (by exact_mod_cast z)
  have peq (D : Finset (ℕ×ℕ)) (hd : D∈F) :
      d (D.erase (mark D))*v (mark D) = (D.prod v:ℕ) := by
    dsimp [d]
    exact_mod_cast prod_erase_mul D v (pick D hd).1
  have image : F.image split⊆W := by
    intro w hw
    obtain ⟨D,dF,rfl⟩ := mem_image.mp hw
    obtain ⟨mD,mZ⟩ := pick D dF
    have sub := (data D dF).1
    have inc := (erase_subset (mark D) D).trans sub
    refine mem_sigma.mpr ⟨mem_powerset.mpr inc, mem_filter.mpr ⟨sub mD,mZ,?_,?_⟩⟩
    · change X≤d (D.erase (mark D))*v (mark D)
      rw [peq D dF]
      exact (data D dF).2.1
    · change d (D.erase (mark D))*v (mark D)≤2*X
      rw [peq D dF]
      exact (data D dF).2.2.1
  have inj : Set.InjOn split (↑F : Set (Finset (ℕ×ℕ))) := by
    intro D dF E eF eq
    have q := congrArg (fun w : Σ _ : Finset (ℕ×ℕ), ℕ×ℕ => insert w.2 w.1) eq
    simpa only [split,insert_erase (pick D dF).1,insert_erase (pick E eF).1] using q
  have sumImage : ∑ D ∈ F, (1:ℝ)/(D.prod v:ℕ) = ∑ a ∈ F.image split, wt a := by
    rw [sum_image (fun _ hd _ he eq => inj hd he eq)]
    apply sum_congr rfl
    intro D hd
    change 1/(D.prod v:ℕ) = (1/d (D.erase (mark D)))*(1/(v (mark D):ℕ))
    rw [← peq D hd,one_div,mul_inv]
    simp only [one_div]
  have count (E : Finset (ℕ×ℕ)) (eP : E⊆P) :
      (∑ u ∈ T E, (1:ℝ)/(v u:ℕ))≤2*K/log Z := by
    have ep : 0<E.prod v := prod_pos (fun u hu => vp u (eP hu))
    have er : 0<d E := Nat.cast_pos.mpr ep
    let N := ⌊2*X/d E⌋₊
    have cap (u : ℕ×ℕ) (hu : u∈T E) : v u≤N := by
      apply Nat.le_floor
      apply (le_div_iff₀ er).mpr
      simpa only [mul_comm] using (mem_filter.mp hu).2.2.2
    by_cases empty : T E=∅
    · rw [empty,sum_empty]; positivity
    obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr empty
    have hz : Z≤N := (mem_filter.mp hu).2.1.trans (cap u hu)
    have hlog : log (Z:ℝ) ≤ log (N:ℝ) :=
      log_le_log (by exact_mod_cast (show 0<Z by omega)) (by exact_mod_cast hz)
    have h := capped_prime_power_band_count_log (T E) N (by omega)
      (fun p pp => ⟨(prime p (mem_filter.mp pp).1).1,(prime p (mem_filter.mp pp).1).2,cap p pp⟩)
    have top : (N:ℝ)≤2*X/d E := Nat.floor_le (by positivity)
    have hN : ((T E).card:ℝ) ≤ K*(2*X/d E)/log Z :=
      h.trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left top K0) zl hlog)
    calc
      _ ≤ ∑ _u ∈ T E, d E/X := by
        apply sum_le_sum
        intro u hu
        have vR : (0:ℝ)<(v u:ℕ) := Nat.cast_pos.mpr (vp u (mem_filter.mp hu).1)
        apply (div_le_div_iff₀ vR xp).mpr
        rw [one_mul]
        exact (mem_filter.mp hu).2.2.1
      _ = ((T E).card:ℝ)*(d E/X) := by simp
      _ ≤ (K*(2*X/d E)/log Z)*(d E/X) :=
        mul_le_mul_of_nonneg_right hN (div_nonneg er.le xp.le)
      _ = _ := by field_simp [er.ne',xp.ne']; ring
  have expMass : (∑ E ∈ P.powerset, 1/d E)≤exp μ := by
    have term (E : Finset (ℕ×ℕ)) : 1/d E=∏ u ∈ E, (1:ℝ)/↑(v u) := by
      rw [prod_div_distrib,prod_const_one]; simp only [d,Nat.cast_prod]
    simp_rw [term]
    have h := prod_add (fun u : ℕ×ℕ => (1:ℝ)/↑(v u)) (fun _ => (1:ℝ)) P
    simp only [prod_const_one,mul_one] at h
    rw [← h,exp_sum]
    exact prod_le_prod (fun u _ => by positivity) (fun u _ => add_one_le_exp _)
  rw [sumImage]
  refine (sum_le_sum_of_subset_of_nonneg image (fun w _ _ => by dsimp [wt,d]; positivity)).trans ?_
  rw [sum_sigma]
  calc
    _ ≤ ∑ E ∈ P.powerset, (2*K/log Z)*(1/d E) := by
      apply sum_le_sum
      intro E hE
      simp only [wt,← mul_sum]
      exact (mul_le_mul_of_nonneg_left (count E (mem_powerset.mp hE))
        (by dsimp [d]; positivity)).trans_eq (mul_comm _ _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left expMass (by positivity)

end
end Erdos708
