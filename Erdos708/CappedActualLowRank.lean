import Erdos708.CappedActualShortBanks

namespace Erdos708
open Finset Real
noncomputable section

/-- §7 low total rank: mark a large full atom and sum over its
complement. The candidate pool need not have distinct prime bases. -/
theorem capped_actual_marked_atom_weight (P : Finset (ℕ×ℕ)) (Z N : ℕ) (z : 1<Z)
    (C : ℝ) (cn : 0≤C)
    (prime : ∀ u ∈ P, u.1.Prime ∧ 0<u.2)
    (F : Finset (Finset (ℕ×ℕ)))
    (data : ∀ D ∈ F, D⊆P ∧ D.prod cappedActualAtomValue≤N ∧
      ∃ u∈D, Z≤cappedActualAtomValue u) :
    let K := 6+2*log 4+16/log 2
    let μ := ∑ u ∈ P, (1:ℝ)/(cappedActualAtomValue u:ℕ)
    (∑ D ∈ F, C^D.card)≤C*(K*(N:ℝ)/log Z)*exp (C*μ) := by
  classical
  intro K μ
  let v := cappedActualAtomValue
  let mark : Finset (ℕ×ℕ) → ℕ×ℕ := fun D =>
    if h : D∈F then Classical.choose (data D h).2.2 else (0,0)
  have pick (D : Finset (ℕ×ℕ)) (h : D∈F) : mark D∈D ∧ Z≤v (mark D) := by
    simpa only [mark,dif_pos h] using Classical.choose_spec (data D h).2.2
  let T (E : Finset (ℕ×ℕ)) := P.filter (fun u => Z≤v u ∧ v u≤N/(E.prod v))
  let split (D : Finset (ℕ×ℕ)) : Σ _ : Finset (ℕ×ℕ), ℕ×ℕ := ⟨D.erase (mark D),mark D⟩
  let W := P.powerset.sigma T
  let wt (w : Σ _ : Finset (ℕ×ℕ), ℕ×ℕ) := C*C^w.1.card
  have vp (u : ℕ×ℕ) (h : u∈P) : 0<v u := pow_pos (prime u h).1.pos _
  have K0 : 0≤K := by
    have l2 : 0<log (2:ℝ) := log_pos (by norm_num)
    have l4 : 0<log (4:ℝ) := log_pos (by norm_num)
    dsimp [K]
    positivity
  have zl : 0<log (Z:ℝ) := log_pos (by exact_mod_cast z)
  have image : F.image split⊆W := by
    intro w hw
    obtain ⟨D,dF,rfl⟩ := mem_image.mp hw
    obtain ⟨mD,mZ⟩ := pick D dF
    have sub := (data D dF).1
    have inc := (erase_subset (mark D) D).trans sub
    have ep : 0<(D.erase (mark D)).prod v := prod_pos (fun u hu => vp u (inc hu))
    refine mem_sigma.mpr ⟨mem_powerset.mpr inc, mem_filter.mpr ⟨sub mD,mZ,?_⟩⟩
    change v (mark D)≤N/((D.erase (mark D)).prod v)
    apply (Nat.le_div_iff_mul_le ep).mpr
    rw [mul_comm,prod_erase_mul D v mD]
    exact (data D dF).2.1
  have inj : Set.InjOn split (↑F : Set (Finset (ℕ×ℕ))) := by
    intro D dF E eF eq
    have q := congrArg (fun w : Σ _ : Finset (ℕ×ℕ), ℕ×ℕ => insert w.2 w.1) eq
    simpa only [split,insert_erase (pick D dF).1,insert_erase (pick E eF).1] using q
  have sumImage : ∑ D ∈ F, C^D.card = ∑ a ∈ F.image split, wt a := by
    rw [sum_image (fun _ hd _ he eq => inj hd he eq)]
    apply sum_congr rfl
    intro D dF
    change C^D.card = C*C^((D.erase (mark D)).card)
    rw [← card_erase_add_one (pick D dF).1,pow_succ,mul_comm]
  have count (E : Finset (ℕ×ℕ)) (eP : E⊆P) :
      ((T E).card:ℝ) ≤ K*((N:ℝ)/↑(E.prod v))/log Z := by
    have ep : 0<E.prod v := prod_pos (fun u hu => vp u (eP hu))
    have er : (0:ℝ)<↑(E.prod v) := Nat.cast_pos.mpr ep
    by_cases empty : T E=∅
    · rw [empty,card_empty,Nat.cast_zero]
      exact div_nonneg (mul_nonneg K0 (div_nonneg (Nat.cast_nonneg _) er.le)) zl.le
    obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr empty
    have hz : Z≤N/(E.prod v) :=
      (mem_filter.mp hu).2.1.trans (mem_filter.mp hu).2.2
    have hlog : log (Z:ℝ) ≤ log ((N/(E.prod v):ℕ):ℝ) :=
      log_le_log (by exact_mod_cast (show 0<Z by omega)) (by exact_mod_cast hz)
    have h := capped_prime_power_band_count_log (T E) (N/(E.prod v)) (by omega)
      (fun p pp => ⟨(prime p (mem_filter.mp pp).1).1,(prime p (mem_filter.mp pp).1).2,
         (mem_filter.mp pp).2.2⟩)
    have div : ((N/(E.prod v):ℕ):ℝ)≤(N:ℝ)/↑(E.prod v) := by
      apply (le_div_iff₀ er).mpr
      exact_mod_cast Nat.div_mul_le_self N (E.prod v)
    exact h.trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left div K0) zl hlog)
  have weighted :
      (∑ E ∈ P.powerset, C^E.card/↑(E.prod v)) ≤ exp (C*μ) := by
    have term (E : Finset (ℕ×ℕ)) : C^E.card/↑(E.prod v)=∏ u ∈ E, C/↑(v u) := by
      rw [prod_div_distrib,prod_const,Nat.cast_prod]
    simp_rw [term]
    have expo : C*μ = ∑ u ∈ P, C/↑(v u) := by
      dsimp [μ,v]
      rw [mul_sum]
      apply sum_congr rfl
      intro u _
      ring
    have h := prod_add (fun u : ℕ×ℕ => C/↑(v u)) (fun _ => (1:ℝ)) P
    simp only [prod_const_one,mul_one] at h
    rw [← h,expo,exp_sum]
    exact prod_le_prod (fun u _ => by positivity) (fun u _ => add_one_le_exp _)
  rw [sumImage]
  refine (sum_le_sum_of_subset_of_nonneg image (fun w _ _ => by dsimp [wt]; positivity)).trans ?_
  rw [sum_sigma]
  calc
    _ ≤ ∑ E ∈ P.powerset, (C*(K*(N:ℝ)/log Z))*(C^E.card/↑(E.prod v)) := by
      apply sum_le_sum
      intro E hE
      have q := mul_le_mul_of_nonneg_right (count E (mem_powerset.mp hE)) (by positivity : 0≤C*C^E.card)
      simp only [wt,sum_const,nsmul_eq_mul]
      exact q.trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left weighted (by positivity)


/-- The full-atom cofactor count with a truncated rank and the
power of reciprocal mass used by §7. -/
theorem capped_actual_marked_atom_count (P : Finset (ℕ×ℕ)) (Z N r : ℕ) (z : 1<Z)
    (prime : ∀ u ∈ P, u.1.Prime ∧ 0<u.2)
    (F : Finset (Finset (ℕ×ℕ)))
    (data : ∀ D ∈ F, D⊆P ∧ D.prod cappedActualAtomValue≤N ∧
      ∃ u∈D, Z≤cappedActualAtomValue u)
    (rank : ∀ D ∈ F, D.card≤r) :
    let K := 6+2*log 4+16/log 2
    let μ := ∑ u ∈ P, (1:ℝ)/(cappedActualAtomValue u:ℕ)
    (F.card:ℝ)≤(1+μ)^r*(K*(N:ℝ)/log Z)*exp 1 := by
  classical
  intro Pcount μ
  have P0 : 0≤Pcount := by
    have l2 : 0<log (2:ℝ) := log_pos (by norm_num)
    have l4 : 0<log (4:ℝ) := log_pos (by norm_num)
    dsimp [Pcount]
    positivity
  let C := 1/(1+μ)
  have mn : 0 ≤ μ := sum_nonneg fun _ _ => by positivity
  have cp : 0 < C := by dsimp [C]; positivity
  have cu : C ≤ 1 := by
    dsimp [C]
    exact (div_le_one (by linarith)).mpr (by linarith)
  have lower : (F.card:ℝ)*C^r ≤ ∑ D ∈ F, C^D.card := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro D hD
    exact pow_le_pow_of_le_one cp.le cu (rank D hD)
  have upper := capped_actual_marked_atom_weight P Z N z C cp.le prime F data
  change (∑ D ∈ F, C^D.card)≤C*(Pcount*(N:ℝ)/log Z)*exp (C*μ) at upper
  have expo : Real.exp (C*μ) ≤ Real.exp 1 := by
    apply Real.exp_le_exp.mpr
    dsimp [C]
    rw [div_mul_eq_mul_div,one_mul]
    exact (div_le_one (by linarith)).mpr (by linarith)
  have K : 0 ≤ Pcount*(N:ℝ)/log Z :=
    div_nonneg (mul_nonneg P0 (Nat.cast_nonneg _)) (Real.log_nonneg (by exact_mod_cast z.le))
  have hi : (∑ D ∈ F, C^D.card) ≤ (Pcount*(N:ℝ)/log Z)*Real.exp 1 :=
    upper.trans (mul_le_mul (by nlinarith [mul_nonneg (sub_nonneg.mpr cu) K]) expo
      (Real.exp_pos _).le (by positivity))
  have inv : C^r*(1+μ)^r = 1 := by
    rw [← mul_pow]
    have eq : C*(1+μ)=1 := by dsimp [C]; field_simp [show 1+μ ≠ 0 by linarith]
    rw [eq,one_pow]
  calc
    (F.card:ℝ) = ((F.card:ℝ)*C^r)*(1+μ)^r := by rw [mul_assoc,inv,mul_one]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right (lower.trans hi) (by positivity : 0 ≤ (1+μ)^r)
      convert hh using 1 <;> ring



/-- Count actual low-rank full-atom cofactors in a fixed canonical
source label. A small cofactor costs one row for each integer value. -/
theorem capped_actual_low_rank_cofactor_count
    (A : Finset ℕ) (P : Finset (ℕ×ℕ)) (M h d B Z r : ℕ)
    (hp : 0 < h) (dp : 0 < d) (zp : 1 < Z) (cut : Z^r ≤ B)
    (pr : ∀ p ∈ P, p.1.Prime ∧ 0<p.2)
    (src : A ⊆ window 0 M)
    (fac : ∀ a ∈ A, h*d ∣ a ∧ ∃ D : Finset (ℕ×ℕ),
      D ⊆ P ∧ D.card ≤ r ∧ D.prod cappedActualAtomValue = a/(h*d)) :
    let K := 6+2*log 4+16/log 2
    let μ := ∑ u ∈ P, (1:ℝ)/(cappedActualAtomValue u:ℕ)
    (A.card:ℝ) ≤ B +
      (1+μ)^r*(K*((M/(h*d):ℕ):ℝ)/log Z)*exp 1 := by
  intro K μ
  classical
  let j := h*d
  let S := A.filter (fun a => a/j ≤ B)
  let T := A.filter (fun a => B < a/j)
  have jp : 0 < j := Nat.mul_pos hp dp
  have divs (a : ℕ) (ha : a ∈ A) : j ∣ a := (fac a ha).1
  have inj : Set.InjOn (fun a : ℕ => a/j) (↑A : Set ℕ) := by
    intro a ha b hb eq
    have ea := Nat.div_mul_cancel (divs a ha)
    have eb := Nat.div_mul_cancel (divs b hb)
    change a/j=b/j at eq
    rw [eq,eb] at ea
    exact ea.symm
  have pos (a : ℕ) (ha : a ∈ A) : 0 < a/j := by
    have ap : 0 < a := (mem_Ioc.mp (src ha)).1
    exact Nat.div_pos (Nat.le_of_dvd ap (divs a ha)) jp
  have small : S.card ≤ B := by
    have inc : S.image (· / j) ⊆ window 0 B := by
      intro v hv
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
      obtain ⟨aa,ab⟩ := mem_filter.mp ha
      exact mem_Ioc.mpr ⟨pos a aa,by simpa using ab⟩
    have hc := card_le_card inc
    rw [card_image_of_injOn (fun a ha b hb eq =>
      inj (mem_filter.mp ha).1 (mem_filter.mp hb).1 eq)] at hc
    simpa [window,Nat.card_Ioc] using hc
  let D := fun a : ℕ => if ha : a ∈ A then Classical.choose (fac a ha).2 else ∅
  have spec (a : ℕ) (ha : a ∈ A) :
      D a ⊆ P ∧ (D a).card ≤ r ∧ (D a).prod cappedActualAtomValue = a/j := by
    simpa only [D,dif_pos ha,j] using Classical.choose_spec (fac a ha).2
  have large (a : ℕ) (ha : a ∈ T) :
      ∃ u ∈ D a, Z≤cappedActualAtomValue u := by
    obtain ⟨aa,ab⟩ := mem_filter.mp ha
    have dat := spec a aa
    by_contra! h
    have le : (D a).prod cappedActualAtomValue ≤ Z^(D a).card := by
      rw [← prod_const]
      exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun q hq => (h q hq).le)
    have bound := le.trans ((Nat.pow_le_pow_right (by omega : 0 < Z) dat.2.1).trans cut)
    rw [dat.2.2] at bound
    omega
  let F := T.image D
  have card : F.card=T.card := by
    apply card_image_of_injOn
    intro a ha b hb eq
    have aa := (mem_filter.mp ha).1
    have bb := (mem_filter.mp hb).1
    apply inj aa bb
    change a/j=b/j
    rw [← (spec a aa).2.2,← (spec b bb).2.2,eq]
  have bd := capped_actual_marked_atom_count P Z (M/j) r zp pr F
    (by
      intro E he
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      have aa := (mem_filter.mp ha).1
      have dat := spec a aa
      refine ⟨dat.1,?_,large a ha⟩
      rw [dat.2.2]
      exact Nat.div_le_div_right (by simpa using (mem_Ioc.mp (src aa)).2 : a ≤ M))
    (by
      intro E he
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      exact (spec a (mem_filter.mp ha).1).2.1)
  rw [card] at bd
  have cover : A ⊆ S ∪ T := by
    intro a ha
    by_cases small : a/j ≤ B
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,small⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,lt_of_not_ge small⟩)
  have total : (A.card:ℝ) ≤ (S.card:ℝ)+T.card := by
    exact_mod_cast (card_le_card cover).trans (card_union_le S T)
  exact total.trans (add_le_add (Nat.cast_le.mpr small) bd)

end
end Erdos708
