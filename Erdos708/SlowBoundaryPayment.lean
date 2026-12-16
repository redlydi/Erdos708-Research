import Erdos708.AnalyticFiniteInputs
import Erdos708.DenseAndRarePayments

namespace Erdos708
open Finset Filter
noncomputable section

/-- §8: actual assigned source multiplicity for a first-rare or no-rare
unsaturated profile; all regular labels fit its single actual hinge. -/
theorem slow_boundary_label_payment (A Q R : Finset ℕ) (s M h e U : ℕ)
    (ell : ℝ) (w resource : ℕ → ℝ) (label : ℕ → ℕ)
    (hp : 0 < h) (ep : 0 < e) (hu : 2 ≤ U) (vl : 20 ≤ Real.log (U:ℝ))
    (el : 21 ≤ ell) (wn : ∀ q ∈ Q, 0 ≤ w q)
    (src : A ⊆ window 0 M)
    (assigned : ∀ a ∈ A, label a ∈ Q ∧ h*(e*label a) ∣ a ∧
      ∀ p ∈ primesTo U, ¬p ∣ a/h)
    (free : ∀ q ∈ Q, ∀ p ∈ primesTo U, ¬p ∣ e*q)
    (length : ∀ q ∈ Q, Real.exp (200*ell*Real.log (U:ℝ)) ≤ (M:ℝ)/↑(h*(e*q)))
    (avoid : ∀ q ∈ Q, ∀ r ∈ R,
      r.Prime ∧ U < r ∧ ¬r ∣ h*(e*q) ∧ (r:ℝ) ≤ ((M:ℝ)/↑(h*(e*q)))/U) :
    let I := ((window s M).filter (fun b => h*e ∣ b ∧
      ∀ p ∈ primesTo U, ¬p ∣ b/h)).filter (fun b => ∀ r ∈ R, ¬r ∣ b)
    let C := Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
    let ε := 5*Real.exp (9/10)*Real.exp (-90*ell) + 72*C*reciprocalMass R
    ε ≤ 1/2 →
    (∀ b ∈ I, (Q.filter (· ∣ b)).sum w ≤ resource b) →
    (∑ a ∈ A, w (label a)) ≤ (1+4*ε)*(∑ b ∈ I, resource b) := by
  classical
  intro I C ε small load
  let J := fun q : ℕ => ((window s M).filter (fun b =>
      h*(e*q) ∣ b ∧ ∀ p ∈ primesTo U, ¬p ∣ b/h)).filter
        (fun b => ∀ r ∈ R, ¬r ∣ b)
  have factor : 0 ≤ 1+4*ε := by
    have mass : 0 ≤ reciprocalMass R := sum_nonneg fun _ _ => by positivity
    dsimp [ε,C]
    positivity
  have counts (q : ℕ) (hq : q ∈ Q) :
      ((A.filter (fun a => label a=q)).card:ℝ) ≤ (1+4*ε)*(J q).card := by
    have qp : 0 < e*q := by
      by_contra! no
      have zero : e*q=0 := by omega
      have p2 : 2 ∈ primesTo U := mem_filter.mpr
        ⟨mem_range.mpr (by omega),Nat.prime_two⟩
      exact free q hq 2 p2 (zero ▸ dvd_zero 2)
    have sub : A.filter (fun a => label a=q) ⊆
        (window 0 M).filter (fun a => h*(e*q) ∣ a ∧
          ∀ p ∈ primesTo U, ¬p ∣ a/h) := by
      intro a ha
      obtain ⟨aa,eq⟩ := mem_filter.mp ha
      obtain ⟨_,ad,clean⟩ := assigned a aa
      exact mem_filter.mpr ⟨src aa,eq ▸ ad,clean⟩
    have transfer := slow_forbidden_bank_transfer s M h (e*q) U ell R hp qp
      (free q hq) hu vl el (length q hq) (avoid q hq) small
    exact (Nat.cast_le.mpr (card_le_card sub)).trans transfer
  have source : (∑ a ∈ A, w (label a)) =
      ∑ q ∈ Q, ((A.filter (fun a => label a=q)).card:ℝ)*w q := by
    calc
      _ = ∑ a ∈ A, ∑ q ∈ Q, if label a=q then w q else 0 := by
        apply sum_congr rfl
        intro a ha
        rw [sum_eq_single (label a)]
        · simp
        · intro q hq ne
          simp [Ne.symm ne]
        · intro no
          exact (no (assigned a ha).1).elim
      _ = ∑ q ∈ Q, ∑ a ∈ A, if label a=q then w q else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro q _
        rw [← sum_filter]
        simp [nsmul_eq_mul]
  have target : (∑ q ∈ Q, ((J q).card:ℝ)*w q) ≤
      ∑ b ∈ I, resource b := by
    have sub (q : ℕ) : J q ⊆ I.filter (fun b => q ∣ b) := by
      intro b hb
      obtain ⟨raw,forbid⟩ := mem_filter.mp hb
      obtain ⟨bw,dvd,clean⟩ := mem_filter.mp raw
      have d1 : h*e ∣ b := (show h*e ∣ h*(e*q) by
        rw [← Nat.mul_assoc]; exact dvd_mul_right _ _).trans dvd
      have d2 : q ∣ b := (dvd_mul_left q e).trans ((dvd_mul_left _ h).trans dvd)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨bw,d1,clean⟩,forbid⟩,d2⟩
    calc
      _ ≤ ∑ q ∈ Q, ((I.filter (fun b => q ∣ b)).card:ℝ)*w q := by
        apply sum_le_sum
        intro q hq
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (sub q))) (wn q hq)
      _ = ∑ b ∈ I, ∑ q ∈ Q.filter (· ∣ b), w q := by
        calc
          _ = ∑ q ∈ Q, ∑ b ∈ I, if q ∣ b then w q else 0 := by
            apply sum_congr rfl
            intro q _
            rw [← sum_filter, sum_const, nsmul_eq_mul]
          _ = ∑ b ∈ I, ∑ q ∈ Q, if q ∣ b then w q else 0 := sum_comm
          _ = _ := by simp_rw [sum_filter]
      _ ≤ _ := sum_le_sum load
  change (∑ a ∈ A, w (label a)) ≤ _
  rw [source]
  calc
    _ ≤ ∑ q ∈ Q, (1+4*ε)*(J q).card*w q :=
      sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (counts q hq) (wn q hq)
    _ = (1+4*ε)*(∑ q ∈ Q, ((J q).card:ℝ)*w q) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro q _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left target factor


/-- §8: unsaturated expanded first-rare and no-rare label payments. -/
theorem slow_unsaturated_boundary_payment (A Q R : Finset ℕ) (s M h e U : ℕ)
    (ell c : ℝ) (z Y : ℕ → ℝ) (label : ℕ → ℕ)
    (hp : 0 < h) (ep : 0 < e) (hu : 2 ≤ U) (vl : 20 ≤ Real.log (U:ℝ))
    (el : 21 ≤ ell) (cn : 0 ≤ c) (cu : c ≤ 1) (zn : ∀ q ∈ Q, 0 ≤ z q)
    (src : A ⊆ window 0 M)
    (assigned : ∀ a ∈ A, label a ∈ Q ∧ h*(e*label a) ∣ a ∧
      ∀ p ∈ primesTo U, ¬p ∣ a/h)
    (free : ∀ q ∈ Q, ∀ p ∈ primesTo U, ¬p ∣ e*q)
    (length : ∀ q ∈ Q, Real.exp (200*ell*Real.log (U:ℝ)) ≤ (M:ℝ)/↑(h*(e*q)))
    (avoid : ∀ q ∈ Q, ∀ r ∈ R,
      r.Prime ∧ U < r ∧ ¬r ∣ h*(e*q) ∧ (r:ℝ) ≤ ((M:ℝ)/↑(h*(e*q)))/U) :
    let I := ((window s M).filter (fun b => h*e ∣ b ∧
      ∀ p ∈ primesTo U, ¬p ∣ b/h)).filter (fun b => ∀ r ∈ R, ¬r ∣ b)
    let C := Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
    let ε := 5*Real.exp (9/10)*Real.exp (-90*ell) + 72*C*reciprocalMass R
    ε ≤ 1/2 →
    (∀ b ∈ I, c+(Q.filter (· ∣ b)).sum z ≤ Y b) →
    (∑ a ∈ A, max (c+z (label a)-1) 0) ≤
      (1+4*ε)*(∑ b ∈ I, max (Y b-1) 0) := by
  classical
  intro I C ε small load
  apply slow_boundary_label_payment A Q R s M h e U ell
    (fun q => max (c+z q-1) 0) (fun b => max (Y b-1) 0) label hp ep hu vl el
    (fun _ _ => le_max_right _ _) src assigned free length avoid small
  intro b hb
  have pay := rare_hinge_sum (Q.filter (· ∣ b)) z (1-c) (by linarith)
    (fun q hq => zn q (mem_filter.mp hq).1)
  have eq : (∑ q ∈ Q.filter (· ∣ b), max (c+z q-1) 0) =
      ∑ q ∈ Q.filter (· ∣ b), max (z q-(1-c)) 0 := by
    apply sum_congr rfl
    intro q _
    congr 1 <;> ring
  rw [eq]
  exact pay.trans (max_le_max (by linarith [load b hb]) le_rfl)

/-- §8: large rare labels consume only the actual hinge increment. -/
theorem slow_large_rare_increment_payment (A Q : Finset ℕ) (s M h U : ℕ)
    (ell c : ℝ) (z Y₀ Y : ℕ → ℝ) (label : ℕ → ℕ)
    (hp : 0 < h) (hu : 2 ≤ U) (vl : 20 ≤ Real.log (U:ℝ))
    (el : 21 ≤ ell) (cn : 0 ≤ c) (cu : c ≤ 1) (zn : ∀ q ∈ Q, 0 ≤ z q)
    (src : A ⊆ window 0 M)
    (assigned : ∀ a ∈ A, label a ∈ Q ∧ h*label a ∣ a ∧
      ∀ p ∈ primesTo U, ¬p ∣ a/h)
    (free : ∀ q ∈ Q, ∀ p ∈ primesTo U, ¬p ∣ q)
    (length : ∀ q ∈ Q, Real.exp (200*ell*Real.log (U:ℝ)) ≤ (M:ℝ)/↑(h*q)) :
    let I := (window s M).filter (fun b => h ∣ b ∧ ∀ p ∈ primesTo U, ¬p ∣ b/h)
    let ε := 5*Real.exp (9/10)*Real.exp (-90*ell)
    ε ≤ 1/2 →
    (∀ b ∈ I, c ≤ Y₀ b ∧ Y₀ b+(Q.filter (· ∣ b)).sum z ≤ Y b) →
    (∑ a ∈ A, max (c+z (label a)-1) 0) ≤
      (1+4*ε)*(∑ b ∈ I, (max (Y b-1) 0-max (Y₀ b-1) 0)) := by
  classical
  intro I ε small load
  have e := slow_boundary_label_payment A Q ∅ s M h 1 U ell
    (fun q => max (c+z q-1) 0) (fun b => max (Y b-1) 0-max (Y₀ b-1) 0)
    label hp (by decide) hu vl el (fun _ _ => le_max_right _ _) src
    (by simpa only [one_mul] using assigned)
    (by simpa only [one_mul] using free)
    (by simpa only [one_mul] using length)
    (by simp)
  have es : 5*Real.exp (9/10)*Real.exp (-90*ell) +
      72*Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)*reciprocalMass ∅ ≤ 1/2 := by
    simpa [ε,reciprocalMass] using small
  have pay := e es (by
    intro b hb
    have bi : b ∈ I := by simpa [I] using hb
    have r := rare_increment_payment (Q.filter (· ∣ b)) z c (Y₀ b) (Y b-Y₀ b)
      cn cu (load b bi).1 (fun q hq => zn q (mem_filter.mp hq).1)
      (by linarith [(load b bi).2])
    have eq : (∑ q ∈ Q.filter (· ∣ b), max (c+z q-1) 0) =
        ∑ q ∈ Q.filter (· ∣ b), max (z q-(1-c)) 0 := by
      apply sum_congr rfl
      intro q _
      congr 1 <;> ring
    rw [eq]
    convert r using 1 <;> ring)
  simpa [I,ε,reciprocalMass] using pay


/-- §8: actual first-small-rare saturated profile transfer, with the
base and all included regular labels avoiding earlier rare primes. -/
theorem slow_expanded_saturated_boundary_payment
    (A P R : Finset ℕ) (s M h e U : ℕ) (ell c : ℝ)
    (z Y Y₀ : ℕ → ℝ)
    (hp : 0 < h) (ep : 0 < e) (hu : 2 ≤ U) (vl : 20 ≤ Real.log (U:ℝ))
    (el : 21 ≤ ell) (sat : 1 ≤ c) (zn : ∀ p ∈ P, 0 ≤ z p)
    (src : A ⊆ window 0 M)
    (profile : ∀ a ∈ A, h*e ∣ a ∧ ∀ q ∈ primesTo U, ¬q ∣ a/h)
    (cop : ∀ p ∈ P, (h*e).Coprime p)
    (free : ∀ d ∈ insert 1 P, ∀ q ∈ primesTo U, ¬q ∣ e*d)
    (length : ∀ d ∈ insert 1 P, Real.exp (200*ell*Real.log (U:ℝ)) ≤ (M:ℝ)/↑(h*(e*d)))
    (avoid : ∀ d ∈ insert 1 P, ∀ q ∈ R,
      q.Prime ∧ U < q ∧ ¬q ∣ h*(e*d) ∧ (q:ℝ) ≤ ((M:ℝ)/↑(h*(e*d)))/U)
    (upper : ∀ a ∈ A, Y a ≤ c+(P.filter (· ∣ a)).sum z+1) :
    let I := ((window s M).filter (fun b => h*e ∣ b ∧
      ∀ p ∈ primesTo U, ¬p ∣ b/h)).filter (fun b => ∀ r ∈ R, ¬r ∣ b)
    let C := Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
    let ε := 5*Real.exp (9/10)*Real.exp (-90*ell) + 72*C*reciprocalMass R
    ε ≤ 1/2 →
    (∀ b ∈ I, c+(P.filter (· ∣ b)).sum z ≤ Y₀ b) →
    (∑ a ∈ A, max (Y a-2) 0) ≤ (1+4*ε)*(∑ b ∈ I, max (Y₀ b-1) 0) := by
  classical
  intro I C ε small load
  let J := fun d : ℕ => ((window s M).filter (fun b =>
      h*(e*d) ∣ b ∧ ∀ q ∈ primesTo U, ¬q ∣ b/h)).filter
        (fun b => ∀ r ∈ R, ¬r ∣ b)
  have factor : 0 ≤ 1+4*ε := by
    have mass : 0 ≤ reciprocalMass R := sum_nonneg fun _ _ => by positivity
    dsimp [ε,C]
    positivity
  have cmp (d : ℕ) (hd : d ∈ insert 1 P) (S : Finset ℕ)
      (sub : S ⊆ A) (dvd : ∀ a ∈ S, h*(e*d) ∣ a) :
      (S.card:ℝ) ≤ (1+4*ε)*(J d).card := by
    have dp : 0 < e*d := by
      by_contra! no
      have zero : e*d=0 := by omega
      have p2 : 2 ∈ primesTo U := mem_filter.mpr
        ⟨mem_range.mpr (by omega),Nat.prime_two⟩
      exact free d hd 2 p2 (zero ▸ dvd_zero 2)
    have inc : S ⊆ (window 0 M).filter (fun a =>
        h*(e*d) ∣ a ∧ ∀ q ∈ primesTo U, ¬q ∣ a/h) := by
      intro a ha
      exact mem_filter.mpr ⟨src (sub ha),dvd a ha,(profile a (sub ha)).2⟩
    exact (Nat.cast_le.mpr (card_le_card inc)).trans
      (slow_forbidden_bank_transfer s M h (e*d) U ell R hp dp
        (free d hd) hu vl el (length d hd) (avoid d hd) small)
  have size : (A.card:ℝ) ≤ (1+4*ε)*I.card := by
    have e := cmp 1 (mem_insert_self _ _) A (fun _ hx => hx)
      (fun a ha => by simpa only [one_mul,mul_one] using (profile a ha).1)
    simpa only [J,I,mul_one] using e
  have counts (p : ℕ) (hp' : p ∈ P) :
      ((A.filter (p ∣ ·)).card:ℝ) ≤ (1+4*ε)*((I.filter (p ∣ ·)).card:ℝ) := by
    have cmpP := cmp p (mem_insert_of_mem hp') (A.filter (p ∣ ·)) (filter_subset _ _)
      (by
        intro a ha
        obtain ⟨aa,pa⟩ := mem_filter.mp ha
        rw [← Nat.mul_assoc]
        exact (cop p hp').mul_dvd_of_dvd_of_dvd (profile a aa).1 pa)
    have sub : J p ⊆ I.filter (p ∣ ·) := by
      intro b hb
      obtain ⟨raw,forbid⟩ := mem_filter.mp hb
      obtain ⟨bw,dvd,clean⟩ := mem_filter.mp raw
      have d1 : h*e ∣ b := (show h*e ∣ h*(e*p) by
        exact ⟨p, by ring⟩).trans dvd
      have d2 : p ∣ b := (dvd_mul_left p e).trans ((dvd_mul_left _ h).trans dvd)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨bw,d1,clean⟩,forbid⟩,d2⟩
    exact cmpP.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sub)) factor)
  let W := fun a : ℕ => c-1+(P.filter (· ∣ a)).sum z
  have expand (S : Finset ℕ) : S.sum W = (S.card:ℝ)*(c-1) +
      ∑ p ∈ P, ((S.filter (p ∣ ·)).card:ℝ)*z p := by
    unfold W
    simp_rw [sum_filter]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm]
    congr 1
    apply sum_congr rfl
    intro p _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  have pay : A.sum W ≤ (1+4*ε)*I.sum W := by
    rw [expand, expand, mul_add, mul_sum]
    apply add_le_add
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right size (sub_nonneg.mpr sat)
    · apply sum_le_sum
      intro p hp'
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (counts p hp') (zn p hp')
  have lower : I.sum W ≤ ∑ b ∈ I, max (Y₀ b-1) 0 := by
    apply sum_le_sum
    intro b hb
    apply le_max_of_le_left
    dsimp [W]
    linarith [load b hb]
  have bound : (∑ a ∈ A, max (Y a-2) 0) ≤ A.sum W := by
    apply sum_le_sum
    intro a ha
    apply max_le
    · dsimp [W]
      linarith [upper a ha]
    · dsimp [W]
      have nn : 0 ≤ (P.filter (· ∣ a)).sum z := sum_nonneg fun p hq => zn p (mem_filter.mp hq).1
      linarith
  exact bound.trans (pay.trans (mul_le_mul_of_nonneg_left lower factor))


/-- §8: first-small-rare labels, including 1 for no rare prime, give
an actual disjoint partition of the target profile. -/
theorem slow_first_rare_profile_partition
    (I E : Finset ℕ) (pr : ∀ p ∈ E, p.Prime) :
    let F := insert 1 E
    let R := fun e : ℕ => E.filter (fun q => e=1 ∨ q<e)
    let B := fun e : ℕ => I.filter (fun b => e ∣ b ∧ ∀ q ∈ R e, ¬q ∣ b)
    Set.PairwiseDisjoint (↑F : Set ℕ) B ∧ F.biUnion B=I := by
  classical
  intro F R B
  have unique (e f b : ℕ) (ee : e ∈ F) (ff : f ∈ F)
      (eb : b ∈ B e) (fb : b ∈ B f) : e=f := by
    obtain ⟨_,ed,ef⟩ := mem_filter.mp eb
    obtain ⟨_,fd,fg⟩ := mem_filter.mp fb
    by_contra ne
    have eE : e=1 ∨ e ∈ E := mem_insert.mp ee
    have fE : f=1 ∨ f ∈ E := mem_insert.mp ff
    rcases eE with e1|eE
    · have fE : f ∈ E := fE.resolve_left (by omega)
      exact ef f (mem_filter.mpr ⟨fE,Or.inl e1⟩) fd
    · rcases fE with f1|fE
      · exact fg e (mem_filter.mpr ⟨eE,Or.inl f1⟩) ed
      · rcases lt_or_gt_of_ne ne with lt|lt
        · exact fg e (mem_filter.mpr ⟨eE,Or.inr lt⟩) ed
        · exact ef f (mem_filter.mpr ⟨fE,Or.inr lt⟩) fd
  constructor
  · intro e ee f ff ne
    exact Finset.disjoint_left.mpr fun b eb fb => ne (unique e f b ee ff eb fb)
  · apply Subset.antisymm
    · intro b hb
      obtain ⟨e,he,hb⟩ := mem_biUnion.mp hb
      exact (mem_filter.mp hb).1
    · intro b hb
      let S := E.filter (· ∣ b)
      by_cases ne : S.Nonempty
      · let e := S.min' ne
        have em : e ∈ S := min'_mem S ne
        obtain ⟨ee,ed⟩ := mem_filter.mp em
        have e1 : e ≠ 1 := (pr e ee).ne_one
        refine mem_biUnion.mpr ⟨e,mem_insert_of_mem ee,mem_filter.mpr ⟨hb,ed,?_⟩⟩
        intro q hq qd
        obtain ⟨qe,lt⟩ := mem_filter.mp hq
        have qm : q ∈ S := mem_filter.mpr ⟨qe,qd⟩
        exact (not_lt_of_ge (min'_le S q qm)) (lt.resolve_left e1)
      · refine mem_biUnion.mpr ⟨1,mem_insert_self _ _,mem_filter.mpr ⟨hb,one_dvd b,?_⟩⟩
        intro q hq qd
        exact ne ⟨q,mem_filter.mpr ⟨(mem_filter.mp hq).1,qd⟩⟩


/-- §8: combine the large-rare increment and the two expanded profile
payments using the actual first-rare disjoint partition. This assembly
does not assert that the arithmetic hypotheses for every profile hold. -/
theorem slow_boundary_three_resource_assembly
    (A I E G : Finset ℕ) (rows : ℕ → Finset ℕ)
    (Y Y₀ c : ℕ → ℝ) (ε ξ : ℝ)
    (pr : ∀ p ∈ E, p.Prime) (ep : 0 ≤ ε) (xp : 0 ≤ ξ)
    (mono : ∀ b ∈ I, Y₀ b ≤ Y b) :
    let F := insert 1 E
    let R := fun e : ℕ => E.filter (fun q => e=1 ∨ q<e)
    let B := fun e : ℕ => I.filter (fun b => e ∣ b ∧ ∀ q ∈ R e, ¬q ∣ b)
    A ⊆ G ∪ F.biUnion rows →
    (∑ a ∈ G, max (Y a-2) 0) ≤
      (1+4*ε)*(∑ b ∈ I, (max (Y b-1) 0-max (Y₀ b-1) 0))+ξ*G.card →
    (∀ e ∈ F, 1 ≤ c e →
      (∑ a ∈ rows e, max (Y a-2) 0) ≤ (1+4*ε)*(∑ b ∈ B e, max (Y₀ b-1) 0)) →
    (∀ e ∈ F, c e < 1 →
      (∑ a ∈ rows e, max (Y a-2) 0) ≤ (1+4*ε)*(∑ b ∈ B e, max (Y₀ b-1) 0)+ξ*(rows e).card) →
    (∑ a ∈ A, max (Y a-2) 0) ≤
      (1+4*ε)*(∑ b ∈ I, max (Y b-1) 0)+
        ξ*((G.card:ℝ)+∑ e ∈ F, ((rows e).card:ℝ)) := by
  classical
  intro F R B cover big sat unsat
  have partition := slow_first_rare_profile_partition I E pr
  change Set.PairwiseDisjoint (↑F : Set ℕ) B ∧ F.biUnion B=I at partition
  let w := fun a : ℕ => max (Y a-2) 0
  let v := fun b : ℕ => max (Y₀ b-1) 0
  have wn : ∀ a, 0 ≤ w a := fun _ => le_max_right _ _
  have union_le (S T : Finset ℕ) : (S∪T).sum w ≤ S.sum w+T.sum w := by
    have eq : (S∪T).sum w = S.sum w+(T\S).sum w := by
      rw [← sum_union (disjoint_sdiff : Disjoint S (T\S)),union_sdiff_self_eq_union]
    rw [eq]
    exact add_le_add_left (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun a _ _ => wn a)) _
  have rows_le : (F.biUnion rows).sum w ≤ ∑ e ∈ F, (rows e).sum w := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert e F he ih =>
      rw [biUnion_insert,sum_insert he]
      exact (union_le (rows e) (F.biUnion rows)).trans (add_le_add_left ih _)
  have src : A.sum w ≤ G.sum w+∑ e ∈ F,(rows e).sum w :=
    (sum_le_sum_of_subset_of_nonneg cover (fun a _ _ => wn a)).trans
      ((union_le G (F.biUnion rows)).trans (add_le_add_left rows_le _))
  have each (e : ℕ) (he : e ∈ F) :
      (rows e).sum w ≤ (1+4*ε)*(B e).sum v+ξ*(rows e).card := by
    by_cases h : 1 ≤ c e
    · exact (sat e he h).trans (le_add_of_nonneg_right (by positivity))
    · exact unsat e he (lt_of_not_ge h)
  have paid := sum_le_sum each
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_biUnion partition.1,partition.2] at paid
  have hinge : (∑ b ∈ I, (max (Y b-1) 0-max (Y₀ b-1) 0))+I.sum v =
      ∑ b ∈ I, max (Y b-1) 0 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro b _
    dsimp [v]
    ring
  change A.sum w ≤ _
  calc
    _ ≤ G.sum w+∑ e ∈ F,(rows e).sum w := src
    _ ≤ _ := by
      have bd := add_le_add big paid
      change G.sum w+∑ e ∈ F,(rows e).sum w ≤ _ at bd
      linarith only [bd,congrArg (fun x : ℝ => (1+4*ε)*x) hinge]


/-- §8: the three boundary transfers on the arithmetic banks of one
exact small-prime profile. The geometry and source load bounds remain
explicit inputs, rather than assuming any of the payment inequalities. -/
theorem slow_actual_profile_boundary_payment
    (A E G Q : Finset ℕ) (rows P : ℕ → Finset ℕ)
    (s M h U : ℕ) (ell c ξ : ℝ) (z Y Y₀ core : ℕ → ℝ)
    (labelG : ℕ → ℕ) (label : ℕ → ℕ → ℕ)
    (hp : 0 < h) (hu : 2 ≤ U) (vl : 20 ≤ Real.log (U:ℝ))
    (el : 21 ≤ ell) (cn : 0 ≤ c) (cu : c ≤ 1) (xp : 0 ≤ ξ)
    (pr : ∀ e ∈ E, e.Prime)
    (copE : ∀ e ∈ insert 1 E, h.Coprime e)
    (ep : ∀ e ∈ insert 1 E, 0 < e)
    (zn : ∀ q, 0 ≤ z q)
    (srcG : G ⊆ window 0 M)
    (src : ∀ e ∈ insert 1 E, rows e ⊆ window 0 M)
    (cover : A ⊆ G ∪ (insert 1 E).biUnion rows)
    (assG : ∀ a ∈ G, labelG a ∈ Q ∧ h*labelG a ∣ a ∧
      ∀ p ∈ primesTo U, ¬p ∣ a/h)
    (freeG : ∀ q ∈ Q, ∀ p ∈ primesTo U, ¬p ∣ q)
    (lenG : ∀ q ∈ Q, Real.exp (200*ell*Real.log (U:ℝ)) ≤ (M:ℝ)/↑(h*q))
    (upperG : ∀ a ∈ G, Y a ≤ c+z (labelG a)+1+ξ)
    (coreN : ∀ e ∈ insert 1 E, 0 ≤ core e)
    (prof : ∀ e ∈ insert 1 E, ∀ a ∈ rows e,
      h*e ∣ a ∧ ∀ p ∈ primesTo U, ¬p ∣ a/h)
    (copP : ∀ e ∈ insert 1 E, ∀ q ∈ P e, (h*e).Coprime q)
    (assU : ∀ e ∈ insert 1 E, core e < 1 → ∀ a ∈ rows e,
      label e a ∈ P e ∧ h*(e*label e a) ∣ a)
    (upperS : ∀ e ∈ insert 1 E, 1 ≤ core e → ∀ a ∈ rows e,
      Y a ≤ core e+((P e).filter (· ∣ a)).sum z+1)
    (upperU : ∀ e ∈ insert 1 E, core e < 1 → ∀ a ∈ rows e,
      Y a ≤ core e+z (label e a)+1+ξ)
    (free : ∀ e ∈ insert 1 E, ∀ d ∈ insert 1 (P e), ∀ p ∈ primesTo U, ¬p ∣ e*d)
    (len : ∀ e ∈ insert 1 E, ∀ d ∈ insert 1 (P e),
      Real.exp (200*ell*Real.log (U:ℝ)) ≤ (M:ℝ)/↑(h*(e*d)))
    (avoid : ∀ e ∈ insert 1 E, ∀ d ∈ insert 1 (P e),
      ∀ q ∈ E.filter (fun q => e=1 ∨ q<e),
      q.Prime ∧ U < q ∧ ¬q ∣ h*(e*d) ∧ (q:ℝ) ≤ ((M:ℝ)/↑(h*(e*d)))/U) :
    let I := (window s M).filter (fun b => h ∣ b ∧ ∀ p ∈ primesTo U, ¬p ∣ b/h)
    let R := fun e : ℕ => E.filter (fun q => e=1 ∨ q<e)
    let B := fun e : ℕ => I.filter (fun b => e ∣ b ∧ ∀ q ∈ R e, ¬q ∣ b)
    let C := Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
    let ε := 5*Real.exp (9/10)*Real.exp (-90*ell) + 72*C*reciprocalMass E
    ε ≤ 1/2 →
    (∀ b ∈ I, c ≤ Y₀ b ∧ Y₀ b+(Q.filter (· ∣ b)).sum z ≤ Y b) →
    (∀ e ∈ insert 1 E, ∀ b ∈ B e, core e+((P e).filter (· ∣ b)).sum z ≤ Y₀ b) →
    (∑ a ∈ A, max (Y a-2) 0) ≤
      (1+4*ε)*(∑ b ∈ I, max (Y b-1) 0)+
        ξ*((G.card:ℝ)+∑ e ∈ insert 1 E, ((rows e).card:ℝ)) := by
  classical
  intro I R B C ε small loadG load
  let ε₀ := 5*Real.exp (9/10)*Real.exp (-90*ell)
  let εe := fun e : ℕ => ε₀+72*C*reciprocalMass (R e)
  have mn : 0 ≤ reciprocalMass E := sum_nonneg fun _ _ => by positivity
  have en : 0 ≤ ε := by dsimp [ε,C]; positivity
  have e0le : ε₀ ≤ ε := by
    change ε₀ ≤ ε₀+72*C*reciprocalMass E
    exact le_add_of_nonneg_right (by dsimp [C]; positivity)
  have ele (e : ℕ) : εe e ≤ ε := by
    have mass : reciprocalMass (R e) ≤ reciprocalMass E :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    change ε₀+72*C*reciprocalMass (R e) ≤ ε₀+72*C*reciprocalMass E
    exact add_le_add_left (mul_le_mul_of_nonneg_left mass (by dsimp [C]; positivity)) _
  have bankEq (e : ℕ) (he : e ∈ insert 1 E) :
      ((window s M).filter (fun b => h*e ∣ b ∧
        ∀ p ∈ primesTo U, ¬p ∣ b/h)).filter (fun b => ∀ r ∈ R e, ¬r ∣ b) = B e := by
    ext b
    constructor
    · intro hb
      obtain ⟨hb,ban⟩ := mem_filter.mp hb
      obtain ⟨bw,dvd,clean⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨bw,(dvd_mul_right h e).trans dvd,clean⟩,
        (dvd_mul_left e h).trans dvd,ban⟩
    · intro hb
      obtain ⟨hb,ed,ban⟩ := mem_filter.mp hb
      obtain ⟨bw,hd,clean⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨bw,(copE e he).mul_dvd_of_dvd_of_dvd hd ed,clean⟩,ban⟩
  have mono : ∀ b ∈ I, Y₀ b ≤ Y b := by
    intro b hb
    have nn : 0 ≤ (Q.filter (· ∣ b)).sum z := sum_nonneg fun q _ => zn q
    linarith [(loadG b hb).2]
  have addError (S : Finset ℕ) (w : ℕ → ℝ)
      (point : ∀ a ∈ S, Y a ≤ w a+1+ξ) :
      (∑ a ∈ S, max (Y a-2) 0) ≤ (∑ a ∈ S, max (w a-1) 0)+ξ*S.card := by
    calc
      _ ≤ ∑ a ∈ S, (max (w a-1) 0+ξ) := by
        apply sum_le_sum
        intro a ha
        apply max_le
        · linarith [point a ha,le_max_left (w a-1) 0]
        · linarith [le_max_right (w a-1) 0]
      _ = _ := by rw [sum_add_distrib,sum_const,nsmul_eq_mul]; ring
  have big := slow_large_rare_increment_payment G Q s M h U ell c z Y₀ Y labelG
    hp hu vl el cn cu (fun q _ => zn q) srcG assG freeG lenG (e0le.trans small) loadG
  have bigN : 0 ≤ ∑ b ∈ I, (max (Y b-1) 0-max (Y₀ b-1) 0) := by
    apply sum_nonneg
    intro b hb
    exact sub_nonneg.mpr (max_le_max (sub_le_sub_right (mono b hb) 1) le_rfl)
  have big' : (∑ a ∈ G, max (Y a-2) 0) ≤
      (1+4*ε)*(∑ b ∈ I, (max (Y b-1) 0-max (Y₀ b-1) 0))+ξ*G.card := by
    refine (addError G (fun a => c+z (labelG a)) upperG).trans ?_
    change (∑ a ∈ G, max (c+z (labelG a)-1) 0) ≤
      (1+4*ε₀)*(∑ b ∈ I, (max (Y b-1) 0-max (Y₀ b-1) 0)) at big
    exact add_le_add_right (big.trans (mul_le_mul_of_nonneg_right (by linarith only [e0le]) bigN)) _
  apply slow_boundary_three_resource_assembly A I E G rows Y Y₀ core ε ξ pr en xp mono cover big'
  · intro e he sat
    have pay := slow_expanded_saturated_boundary_payment (rows e) (P e) (R e) s M h e U
      ell (core e) z Y Y₀ hp (ep e he) hu vl el sat (fun q _ => zn q)
      (src e he) (prof e he) (copP e he) (free e he) (len e he) (avoid e he) (upperS e he sat)
      ((ele e).trans small) (by rw [bankEq e he]; exact load e he)
    rw [bankEq e he] at pay
    change (∑ a ∈ rows e, max (Y a-2) 0) ≤
      (1+4*εe e)*(∑ b ∈ B e, max (Y₀ b-1) 0) at pay
    exact pay.trans (mul_le_mul_of_nonneg_right (by linarith only [ele e])
      (sum_nonneg fun _ _ => le_max_right _ _))
  · intro e he unsat
    have pay := slow_unsaturated_boundary_payment (rows e) (P e) (R e) s M h e U
      ell (core e) z Y₀ (label e) hp (ep e he) hu vl el (coreN e he) unsat.le
      (fun q _ => zn q) (src e he)
      (fun a ha => ⟨(assU e he unsat a ha).1,(assU e he unsat a ha).2,(prof e he a ha).2⟩)
      (fun d hd => free e he d (mem_insert_of_mem hd))
      (fun d hd => len e he d (mem_insert_of_mem hd))
      (fun d hd => avoid e he d (mem_insert_of_mem hd))
      ((ele e).trans small) (by rw [bankEq e he]; exact load e he)
    rw [bankEq e he] at pay
    change (∑ a ∈ rows e, max (core e+z (label e a)-1) 0) ≤
      (1+4*εe e)*(∑ b ∈ B e, max (Y₀ b-1) 0) at pay
    refine (addError (rows e) (fun a => core e+z (label e a)) (upperU e he unsat)).trans ?_
    exact add_le_add_right (pay.trans (mul_le_mul_of_nonneg_right (by linarith only [ele e])
      (sum_nonneg fun _ _ => le_max_right _ _))) _


/-- §8: after removing the large-rare class, first-rare classification
on the remaining source is disjoint and the additive error is charged
once to each actual source row. -/
theorem slow_boundary_source_class_card
    (A E G : Finset ℕ) (pr : ∀ p ∈ E, p.Prime) (sub : G ⊆ A) :
    let F := insert 1 E
    let R := fun e : ℕ => E.filter (fun q => e=1 ∨ q<e)
    let rows := fun e : ℕ => (A \ G).filter (fun a =>
      e ∣ a ∧ ∀ q ∈ R e, ¬q ∣ a)
    A = G ∪ F.biUnion rows ∧
      (G.card:ℝ) + (∑ e ∈ F, ((rows e).card:ℝ)) = A.card := by
  classical
  intro F R rows
  have part := slow_first_rare_profile_partition (A \ G) E pr
  change Set.PairwiseDisjoint (↑F : Set ℕ) rows ∧ F.biUnion rows = A \ G at part
  have eq : G ∪ (A \ G) = A := by
    ext a
    simp only [mem_union,mem_sdiff]
    constructor
    · rintro (ha|ha)
      · exact sub ha
      · exact ha.1
    · intro ha
      by_cases hg : a ∈ G
      · exact Or.inl hg
      · exact Or.inr ⟨ha,hg⟩
  have cnt : (∑ e ∈ F, ((rows e).card:ℝ)) = ((A \ G).card:ℝ) := by
    calc
      _ = ∑ e ∈ F, ∑ _a ∈ rows e, (1:ℝ) := by simp [nsmul_eq_mul]
      _ = _ := by
        rw [← sum_biUnion part.1,part.2]
        simp [nsmul_eq_mul]
  constructor
  · rw [part.2,eq]
  · rw [cnt]
    exact_mod_cast (show G.card + (A \ G).card = A.card by
      rw [← card_union_of_disjoint (disjoint_sdiff : Disjoint G (A \ G)),eq])

/-- §8: sum the actual fixed-profile payments across smooth exact profiles.
Both source and target are partitioned by their exact small-prime part;
the target need not be exhausted, and no hinge is charged twice. -/
theorem slow_boundary_sum_exact_profiles
    (A I F : Finset ℕ) (U : ℕ) (Y Z : ℕ → ℝ) (ε ξ : ℝ)
    (apos : ∀ a ∈ A, 0 < a) (ipos : ∀ b ∈ I, 0 < b)
    (hp : ∀ h ∈ F, 0 < h)
    (smooth : ∀ h ∈ F, ∀ p : ℕ, p.Prime → p ∣ h → p ∈ primesTo U)
    (en : 0 ≤ ε) :
    let S := fun (X : Finset ℕ) (h : ℕ) =>
      X.filter (fun b => h ∣ b ∧ ∀ p ∈ primesTo U, ¬p ∣ b/h)
    A ⊆ F.biUnion (S A) →
    (∀ h ∈ F, (∑ a ∈ S A h, max (Y a-2) 0) ≤
      (1+4*ε)*(∑ b ∈ S I h, max (Z b-1) 0)+ξ*((S A h).card:ℝ)) →
    (∑ a ∈ A, max (Y a-2) 0) ≤
      (1+4*ε)*(∑ b ∈ I, max (Z b-1) 0)+ξ*(A.card:ℝ) := by
  classical
  intro S cover pay
  have dis (X : Finset ℕ) (pos : ∀ b ∈ X, 0 < b) :
      Set.PairwiseDisjoint (↑F : Set ℕ) (S X) := by
    intro h hh k hk ne
    apply disjoint_left.mpr
    intro b bh bk
    obtain ⟨bx,hd,hc⟩ := mem_filter.mp bh
    obtain ⟨_,kd,kc⟩ := mem_filter.mp bk
    exact ne ((slow_exact_profile_partition U b (pos b bx)).unique
      ⟨hp h hh,hd,smooth h hh,hc⟩ ⟨hp k hk,kd,smooth k hk,kc⟩)
  have incl (X : Finset ℕ) : F.biUnion (S X) ⊆ X := by
    intro b hb
    obtain ⟨h,_,bh⟩ := mem_biUnion.mp hb
    exact (mem_filter.mp bh).1
  have eqA : F.biUnion (S A) = A := Subset.antisymm (incl A) cover
  have cnt : (∑ h ∈ F, ((S A h).card:ℝ)) = (A.card:ℝ) := by
    calc
      _ = ∑ h ∈ F, ∑ _a ∈ S A h, (1:ℝ) := by simp [nsmul_eq_mul]
      _ = _ := by rw [← sum_biUnion (dis A apos),eqA]; simp [nsmul_eq_mul]
  have target : (∑ h ∈ F, ∑ b ∈ S I h, max (Z b-1) 0) ≤
      ∑ b ∈ I, max (Z b-1) 0 := by
    rw [← sum_biUnion (dis I ipos)]
    exact sum_le_sum_of_subset_of_nonneg (incl I) (fun _ _ _ => le_max_right _ _)
  have paid := sum_le_sum pay
  rw [sum_add_distrib,← mul_sum,← mul_sum,cnt] at paid
  calc
    _ = ∑ h ∈ F, ∑ a ∈ S A h, max (Y a-2) 0 := by
      rw [← sum_biUnion (dis A apos),eqA]
    _ ≤ _ := paid.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left target (by linarith)) _)

/-- §8: the final finite dual bookkeeping, restoring discarded source
prices, using separate saturated and unsaturated target resources and
the full entropy budget. The remaining analytic estimates are explicit. -/
theorem slow_density_restore_boundary
    (A D S T I Is Iu : Finset ℕ) (Z Y : ℕ → ℝ)
    (ε ξ δ satErr P loss : ℝ)
    (en : 0 ≤ ε) (xn : 0 ≤ ξ) (dn : 0 ≤ δ)
    (sub : D ⊆ A) (src : S ∪ T = D) (srcDis : Disjoint S T)
    (tgt : Is ∪ Iu ⊆ I) (tgtDis : Disjoint Is Iu)
    (nonneg : ∀ a ∈ D, 0 ≤ Z a)
    (sat : (∑ a ∈ S, Z a) - (∑ b ∈ Is, max (Z b-1) 0) ≤
      2*(S.card:ℝ)+satErr)
    (unsat : (∑ a ∈ T, max (Y a-2) 0) ≤
      (1+4*ε)*(∑ b ∈ Iu, max (Y b-1) 0)+ξ*(T.card:ℝ))
    (approx : ∀ a ∈ T, Z a ≤ Y a+δ)
    (lower : ∀ b ∈ Iu, Y b ≤ Z b)
    (entropy : (∑ b ∈ Iu, max (Z b-1) 0) ≤ P)
    (deleted : (∑ a ∈ A \ D, Z a) ≤ loss) :
    objective A I Z ≤ 2*(A.card:ℝ)+satErr+4*ε*P+(ξ+δ)*(A.card:ℝ)+loss := by
  classical
  have rows : (∑ a ∈ T, Z a) ≤
      (2+δ)*(T.card:ℝ)+(∑ a ∈ T, max (Y a-2) 0) := by
    calc
      _ ≤ ∑ a ∈ T, (2+δ+max (Y a-2) 0) := by
        apply sum_le_sum
        intro a ha
        linarith only [approx a ha,le_max_left (Y a-2) (0:ℝ)]
      _ = _ := by rw [sum_add_distrib,sum_const,nsmul_eq_mul]; ring
  have lo : (∑ b ∈ Iu, max (Y b-1) 0) ≤
      ∑ b ∈ Iu, max (Z b-1) 0 :=
    sum_le_sum fun b hb => max_le_max (sub_le_sub_right (lower b hb) 1) le_rfl
  have target : (∑ b ∈ Is, max (Z b-1) 0)+(∑ b ∈ Iu, max (Z b-1) 0) ≤
      ∑ b ∈ I, max (Z b-1) 0 := by
    rw [← sum_union tgtDis]
    exact sum_le_sum_of_subset_of_nonneg tgt (fun _ _ _ => le_max_right _ _)
  have pen : (∑ b ∈ Iu, max (Y b-1) 0) ≤ P := by
    exact lo.trans entropy
  have err := mul_le_mul_of_nonneg_left pen (show 0 ≤ 4*ε by positivity)
  have pay : (∑ a ∈ T, Z a)-(∑ b ∈ Iu, max (Z b-1) 0) ≤
      2*(T.card:ℝ)+(ξ+δ)*(T.card:ℝ)+4*ε*P := by
    linarith only [rows,unsat,lo,err]
  have cnt : (S.card:ℝ)+T.card ≤ A.card := by
    have c := card_le_card sub
    rw [← src,card_union_of_disjoint srcDis] at c
    exact_mod_cast c
  have tc : (T.card:ℝ) ≤ A.card := by
    have c : 0 ≤ (S.card:ℝ) := by positivity
    linarith
  have cc := mul_le_mul_of_nonneg_left cnt (show (0:ℝ) ≤ 2 by norm_num)
  have ee := mul_le_mul_of_nonneg_left tc (show 0 ≤ ξ+δ by linarith)
  have restored := objective_le_objective_add_deleted A D I Z nonneg
  unfold objective at restored ⊢
  rw [← src,sum_union srcDis] at restored
  rw [← src] at deleted
  linarith only [restored,deleted,sat,pay,target,cc,ee]


/-- §8 (10): all earlier small-rare primes are absent from the divided
label and fall in the long forbidden-prime range. The label is either
the base label or a regular prime. Both saturated and unsaturated bank
length criteria are permitted. -/
theorem slow_boundary_actual_forbidden_geometry
    (E P : Finset ℕ) (M h U e d : ℕ) (K : ℝ)
    (mp : 0 < M) (hp : 0 < h) (up : 0 < U) (kp : 0 ≤ K)
    (em : e ∈ insert 1 E) (dm : d ∈ insert 1 P)
    (pr : ∀ q ∈ E, q.Prime ∧ U < q ∧ (q:ℝ) ≤ K ∧ ¬q ∣ h)
    (reg : ∀ q ∈ P, q.Prime ∧ q ∉ E)
    (cut : K^3*(U:ℝ)^2 ≤ (M:ℝ)/h)
    (scale : (U:ℝ)^2 ≤ (M:ℝ)/h)
    (long0 : e=1 → (M:ℝ)/h ≤ ((M:ℝ)/↑(h*(e*d)))^2)
    (long1 : e≠1 → (e:ℝ)*U ≤ (M:ℝ)/↑(h*(e*d)) ∨
      (M:ℝ)/↑(h*e) ≤ ((M:ℝ)/↑(h*(e*d)))^2) :
    ∀ q ∈ E.filter (fun q => e=1 ∨ q<e),
      q.Prime ∧ U < q ∧ ¬q ∣ h*(e*d) ∧
        (q:ℝ) ≤ ((M:ℝ)/↑(h*(e*d)))/U := by
  classical
  let N := (M:ℝ)/h
  let H := (M:ℝ)/↑(h*(e*d))
  have ep : 0 < e := by
    rcases mem_insert.mp em with eq|he
    · simp [eq]
    · exact (pr e he).1.pos
  have dp : 0 < d := by
    rcases mem_insert.mp dm with eq|hd
    · simp [eq]
    · exact (reg d hd).1.pos
  have Hp : 0 < H := by dsimp [H]; positivity
  have ur : (0:ℝ) < U := by exact_mod_cast up
  intro q hq
  obtain ⟨qe,earlier⟩ := mem_filter.mp hq
  obtain ⟨qp,qu,qk,qh⟩ := pr q qe
  have qne : ¬q ∣ e := by
    rcases mem_insert.mp em with eq|ee
    · simpa only [eq] using qp.not_dvd_one
    · intro dvd
      exact (earlier.resolve_left (pr e ee).1.ne_one).ne
        ((Nat.prime_dvd_prime_iff_eq qp (pr e ee).1).mp dvd)
  have qnd : ¬q ∣ d := by
    rcases mem_insert.mp dm with eq|dd
    · simpa only [eq] using qp.not_dvd_one
    · intro dvd
      have eq := (Nat.prime_dvd_prime_iff_eq qp (reg d dd).1).mp dvd
      exact (reg d dd).2 (eq ▸ qe)
  refine ⟨qp,qu,?_,?_⟩
  · intro dvd
    rcases qp.dvd_mul.mp dvd with a|b
    · exact qh a
    · exact (qp.dvd_mul.mp b).elim qne qnd
  change (q:ℝ) ≤ H/U
  by_cases e1 : e=1
  · exact slow_no_rare_boundary N K U H q ur kp Hp cut scale (long0 e1) qk
  · have ee : e ∈ E := (mem_insert.mp em).resolve_left e1
    have qr : (q:ℝ) ≤ e := by exact_mod_cast (earlier.resolve_left e1).le
    rcases long1 e1 with room|long
    · exact (le_div_iff₀ ur).mpr ((mul_le_mul_of_nonneg_right qr ur.le).trans room)
    · have er : (0:ℝ) < e := by exact_mod_cast ep
      have ecut : (e:ℝ)^3*(U:ℝ)^2 ≤ N :=
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ er.le (pr e ee).2.2.1 3) (by positivity)).trans cut
      have eq : N/(e:ℝ) = (M:ℝ)/↑(h*e) := by
        dsimp [N]
        push_cast
        rw [div_div]
      exact slow_small_rare_quotient N e U H er ur Hp ecut (eq.symm ▸ long) q qr


/-- §8: instantiate the arithmetic boundary payment with actual disjoint
first-rare source classes and the derived forbidden-prime geometry. -/
theorem slow_actual_profile_boundary_partition
    (A E G Q : Finset ℕ) (rows P : ℕ → Finset ℕ)
    (s M h U : ℕ) (ell c ξ : ℝ) (z Y Y₀ core : ℕ → ℝ)
    (labelG : ℕ → ℕ) (label : ℕ → ℕ → ℕ)
    (hp : 0 < h) (hu : 2 ≤ U) (vl : 20 ≤ Real.log (U:ℝ))
    (el : 21 ≤ ell) (cn : 0 ≤ c) (cu : c ≤ 1) (xp : 0 ≤ ξ)
    (pr : ∀ e ∈ E, e.Prime)
    (copE : ∀ e ∈ insert 1 E, h.Coprime e)
    (ep : ∀ e ∈ insert 1 E, 0 < e)
    (zn : ∀ q, 0 ≤ z q)
    (srcG : G ⊆ window 0 M)
    (src : ∀ e ∈ insert 1 E, rows e ⊆ window 0 M)
    (subG : G ⊆ A)
    (rowEq : ∀ e ∈ insert 1 E, rows e =
      (A \ G).filter (fun a => e ∣ a ∧
        ∀ q ∈ E.filter (fun q => e=1 ∨ q<e), ¬q ∣ a))
    (assG : ∀ a ∈ G, labelG a ∈ Q ∧ h*labelG a ∣ a ∧
      ∀ p ∈ primesTo U, ¬p ∣ a/h)
    (freeG : ∀ q ∈ Q, ∀ p ∈ primesTo U, ¬p ∣ q)
    (lenG : ∀ q ∈ Q, Real.exp (200*ell*Real.log (U:ℝ)) ≤ (M:ℝ)/↑(h*q))
    (upperG : ∀ a ∈ G, Y a ≤ c+z (labelG a)+1+ξ)
    (coreN : ∀ e ∈ insert 1 E, 0 ≤ core e)
    (prof : ∀ e ∈ insert 1 E, ∀ a ∈ rows e,
      h*e ∣ a ∧ ∀ p ∈ primesTo U, ¬p ∣ a/h)
    (copP : ∀ e ∈ insert 1 E, ∀ q ∈ P e, (h*e).Coprime q)
    (assU : ∀ e ∈ insert 1 E, core e < 1 → ∀ a ∈ rows e,
      label e a ∈ P e ∧ h*(e*label e a) ∣ a)
    (upperS : ∀ e ∈ insert 1 E, 1 ≤ core e → ∀ a ∈ rows e,
      Y a ≤ core e+((P e).filter (· ∣ a)).sum z+1)
    (upperU : ∀ e ∈ insert 1 E, core e < 1 → ∀ a ∈ rows e,
      Y a ≤ core e+z (label e a)+1+ξ)
    (free : ∀ e ∈ insert 1 E, ∀ d ∈ insert 1 (P e), ∀ p ∈ primesTo U, ¬p ∣ e*d)
    (len : ∀ e ∈ insert 1 E, ∀ d ∈ insert 1 (P e),
      Real.exp (200*ell*Real.log (U:ℝ)) ≤ (M:ℝ)/↑(h*(e*d)))
    (K : ℝ) (mp : 0 < M) (kp : 0 ≤ K)
    (rare : ∀ q ∈ E, q.Prime ∧ U < q ∧ (q:ℝ) ≤ K ∧ ¬q ∣ h)
    (regular : ∀ e ∈ insert 1 E, ∀ d ∈ P e, d.Prime ∧ d ∉ E)
    (cut : K^3*(U:ℝ)^2 ≤ (M:ℝ)/h)
    (scale : (U:ℝ)^2 ≤ (M:ℝ)/h)
    (long0 : ∀ e ∈ insert 1 E, ∀ d ∈ insert 1 (P e), e=1 →
      (M:ℝ)/h ≤ ((M:ℝ)/↑(h*(e*d)))^2)
    (long1 : ∀ e ∈ insert 1 E, ∀ d ∈ insert 1 (P e), e≠1 →
      (e:ℝ)*U ≤ (M:ℝ)/↑(h*(e*d)) ∨
      (M:ℝ)/↑(h*e) ≤ ((M:ℝ)/↑(h*(e*d)))^2) :
    let I := (window s M).filter (fun b => h ∣ b ∧ ∀ p ∈ primesTo U, ¬p ∣ b/h)
    let R := fun e : ℕ => E.filter (fun q => e=1 ∨ q<e)
    let B := fun e : ℕ => I.filter (fun b => e ∣ b ∧ ∀ q ∈ R e, ¬q ∣ b)
    let C := Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
    let ε := 5*Real.exp (9/10)*Real.exp (-90*ell) + 72*C*reciprocalMass E
    ε ≤ 1/2 →
    (∀ b ∈ I, c ≤ Y₀ b ∧ Y₀ b+(Q.filter (· ∣ b)).sum z ≤ Y b) →
    (∀ e ∈ insert 1 E, ∀ b ∈ B e, core e+((P e).filter (· ∣ b)).sum z ≤ Y₀ b) →
    (∑ a ∈ A, max (Y a-2) 0) ≤
      (1+4*ε)*(∑ b ∈ I, max (Y b-1) 0)+
        ξ*(A.card:ℝ) := by
  classical
  intro I R B C ε small loadG load
  let F := insert 1 E
  let rows' := fun e : ℕ => (A \ G).filter
    (fun a => e ∣ a ∧ ∀ q ∈ R e, ¬q ∣ a)
  have part := slow_boundary_source_class_card A E G pr subG
  change A = G ∪ F.biUnion rows' ∧
    (G.card:ℝ)+(∑ e ∈ F, ((rows' e).card:ℝ)) = A.card at part
  have rowSame : ∀ e ∈ F, rows e = rows' e := by
    intro e he
    exact rowEq e he
  have equal : F.biUnion rows = F.biUnion rows' := by
    ext a
    simp only [mem_biUnion]
    constructor
    · rintro ⟨e,he,ha⟩
      exact ⟨e,he,(rowSame e he) ▸ ha⟩
    · rintro ⟨e,he,ha⟩
      exact ⟨e,he,(rowSame e he).symm ▸ ha⟩
  have cover : A ⊆ G ∪ (insert 1 E).biUnion rows := by
    change A ⊆ G ∪ F.biUnion rows
    rw [equal,← part.1]
  have cnt : (G.card:ℝ)+(∑ e ∈ F, ((rows e).card:ℝ)) = A.card := by
    have eq : (∑ e ∈ F, ((rows e).card:ℝ)) =
        ∑ e ∈ F, ((rows' e).card:ℝ) := by
      apply sum_congr rfl
      intro e he
      rw [rowSame e he]
    rw [eq]
    exact part.2
  have avoid : ∀ e ∈ insert 1 E, ∀ d ∈ insert 1 (P e),
      ∀ q ∈ R e, q.Prime ∧ U < q ∧ ¬q ∣ h*(e*d) ∧
        (q:ℝ) ≤ ((M:ℝ)/↑(h*(e*d)))/U := by
    intro e he d hd
    exact slow_boundary_actual_forbidden_geometry E (P e) M h U e d K
      mp hp (by omega) kp he hd rare (regular e he) cut scale
      (long0 e he d hd) (long1 e he d hd)
  have pay := slow_actual_profile_boundary_payment A E G Q rows P s M h U
    ell c ξ z Y Y₀ core labelG label hp hu vl el cn cu xp pr copE ep zn
    srcG src cover assG freeG lenG upperG coreN prof copP assU upperS upperU
    free len avoid small loadG load
  change (∑ a ∈ A, max (Y a-2) 0) ≤
    (1+4*ε)*(∑ b ∈ I, max (Y b-1) 0)+
      ξ*((G.card:ℝ)+∑ e ∈ F, ((rows e).card:ℝ)) at pay
  rwa [cnt] at pay


/-- §8, equation (1): the ordered limiting argument and exact cap.
The fixed-margin bound must hold uniformly for the original arithmetic
objects; the margin is chosen before taking the eventual density limit. -/
theorem slow_ordered_dual_limit
    (fixed : ∀ δ η : ℝ, 0 < δ → δ ≤ 1 → 0 < η →
      ∀ᶠ t : ℝ in Filter.atTop, ∀ (s M : ℕ) (A : Finset ℕ) (z : ℕ → ℝ),
        A ⊆ window 0 M → 2*A.card ≤ M → A.Nonempty →
        t = Real.log ((M:ℝ)/A.card) → t ≤ 2*Real.log (Real.log M) →
        (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) →
        0 ≤ objective A (window s M)
          (fun b => ∑ p ∈ primesTo M, min (z p*(b.factorization p:ℝ)) 1) →
        objective A (window s M)
          (fun b => ∑ p ∈ primesTo M, min (z p*(b.factorization p:ℝ)) 1) ≤
            (2+δ+η)*(A.card:ℝ)) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t : ℝ in Filter.atTop, ∀ (s M : ℕ) (A : Finset ℕ) (z : ℕ → ℝ),
        A ⊆ window 0 M → 2*A.card ≤ M → A.Nonempty →
        t = Real.log ((M:ℝ)/A.card) → t ≤ 2*Real.log (Real.log M) →
        (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) →
        objective A (window s M)
          (fun b => ∑ p ∈ primesTo M, z p*(b.factorization p:ℝ)) ≤
            (2+ε)*(A.card:ℝ) := by
  intro ε ep
  let δ := min (ε/2) 1
  have dp : 0 < δ := lt_min (by linarith) zero_lt_one
  have du : δ ≤ 1 := min_le_right _ _
  have de : δ ≤ ε/2 := min_le_left _ _
  filter_upwards [fixed δ (ε/2) dp du (by linarith)] with t h
  intro s M A z bank half ne te range price
  have cap := objective_le_capped A M s (primesTo M) z
    (fun a ha => by
      obtain ⟨lo,hi⟩ := mem_Ioc.mp (bank ha)
      exact ⟨lo,by simpa using hi⟩)
    (fun p hp => (mem_filter.mp hp).2) (fun p hp => (price p hp).1)
  apply cap.trans
  by_cases good : 0 ≤ objective A (window s M)
      (fun b => ∑ p ∈ primesTo M, min (z p*(b.factorization p:ℝ)) 1)
  · exact (h s M A z bank half ne te range price good).trans
      (mul_le_mul_of_nonneg_right (by linarith only [de]) (by positivity))
  · exact (le_of_not_ge good).trans (by positivity)


/-- §8: the actual second-largest label has enough quotient room.
The integer product constraint supplies the square-root inequality, and
the profile lower bound supplies the sieve threshold. -/
theorem slow_boundary_second_label_quotient
    (M h e d : ℕ) (T : ℝ)
    (hp : 0 < h) (ep : 0 < e) (dp : 0 < d)
    (prod : h*e*d^2 ≤ M) (tn : 0 ≤ T)
    (threshold : T^2 ≤ (M:ℝ)/↑(h*e)) :
    (M:ℝ)/↑(h*e) ≤ ((M:ℝ)/↑(h*(e*d)))^2 ∧
      T ≤ (M:ℝ)/↑(h*(e*d)) := by
  let N := (M:ℝ)/↑(h*e)
  let H := (M:ℝ)/↑(h*(e*d))
  have hd : (0:ℝ) < d := by exact_mod_cast dp
  have he : (0:ℝ) < (h*e:ℕ) := by exact_mod_cast Nat.mul_pos hp ep
  have eq : H = N/(d:ℝ) := by
    dsimp [H,N]
    rw [div_div]
    push_cast
    ring
  have base : (d:ℝ)^2 ≤ N := by
    apply (le_div_iff₀ he).mpr
    have hc : ((h:ℝ)*e)*((d:ℝ)^2) ≤ (M:ℝ) := by exact_mod_cast prod
    push_cast
    linarith only [hc]
  have hn : 0 ≤ N := by dsimp [N]; positivity
  have hh : 0 ≤ H := by rw [eq]; positivity
  have sq : N ≤ H^2 := by
    rw [eq,div_pow]
    apply (le_div_iff₀ (show 0 < (d:ℝ)^2 by positivity)).mpr
    have hb := mul_le_mul_of_nonneg_left base hn
    nlinarith only [hb]
  refine ⟨sq,?_⟩
  by_cases le : T ≤ H
  · exact le
  · have lt : H < T := lt_of_not_ge le
    have pos := mul_pos (sub_pos.mpr lt) (show 0 < T+H by linarith)
    nlinarith only [threshold,sq,pos]

/-- §8: the two actual label alternatives supply both the sieve
length and every earlier-rare forbidden-prime bound. -/
theorem slow_boundary_label_bank_geometry
    (E P : Finset ℕ) (M h U e d : ℕ) (K T : ℝ)
    (mp : 0 < M) (hp : 0 < h) (up : 0 < U) (kp : 0 ≤ K) (tn : 0 ≤ T)
    (em : e ∈ insert 1 E) (dm : d ∈ insert 1 P)
    (pr : ∀ q ∈ E, q.Prime ∧ U < q ∧ (q:ℝ) ≤ K ∧ ¬q ∣ h)
    (reg : ∀ q ∈ P, q.Prime ∧ q ∉ E)
    (cut : K^3*(U:ℝ)^2 ≤ (M:ℝ)/h)
    (scale : (U:ℝ)^2 ≤ (M:ℝ)/h)
    (threshold : T^2 ≤ (M:ℝ)/↑(h*e))
    (labels : h*e*d^2 ≤ M ∨
      (e≠1 ∧ max T ((e:ℝ)*U) ≤ (M:ℝ)/↑(h*(e*d)))) :
    T ≤ (M:ℝ)/↑(h*(e*d)) ∧
      ∀ q ∈ E.filter (fun q => e=1 ∨ q<e),
        q.Prime ∧ U < q ∧ ¬q ∣ h*(e*d) ∧
          (q:ℝ) ≤ ((M:ℝ)/↑(h*(e*d)))/U := by
  classical
  have ep : 0 < e := by
    rcases mem_insert.mp em with rfl|ee
    · norm_num
    · exact (pr e ee).1.pos
  have dp : 0 < d := by
    rcases mem_insert.mp dm with rfl|dd
    · norm_num
    · exact (reg d dd).1.pos
  rcases labels with prod|room
  · have geo := slow_boundary_second_label_quotient M h e d T hp ep dp prod tn threshold
    refine ⟨geo.2,slow_boundary_actual_forbidden_geometry E P M h U e d K
      mp hp up kp em dm pr reg cut scale ?_ ?_⟩
    · intro one
      simpa [one] using geo.1
    · intro _
      exact Or.inr geo.1
  · refine ⟨(le_max_left _ _).trans room.2,
      slow_boundary_actual_forbidden_geometry E P M h U e d K
        mp hp up kp em dm pr reg cut scale ?_ ?_⟩
    · intro one
      exact (room.1 one).elim
    · intro _
      exact Or.inl ((le_max_right _ _).trans room.2)


/-- §8: the profile-dependent threshold is bounded by the square root of the actual quotient. -/
theorem slow_boundary_profile_threshold
    (E : Finset ℕ) (M h U e : ℕ) (K P₀ : ℝ)
    (ep : 0 < e) (up : 0 < U) (pn : 0 ≤ P₀)
    (em : e ∈ insert 1 E)
    (rare : ∀ q ∈ E, (q:ℝ) ≤ K)
    (cut : K^3*(U:ℝ)^2 ≤ (M:ℝ)/h)
    (scale : (U:ℝ)^2 ≤ (M:ℝ)/h)
    (pcut : P₀^3 ≤ (M:ℝ)/h) :
    (max P₀ ((e:ℝ)*U))^2 ≤ (M:ℝ)/↑(h*e) := by
  let N := (M:ℝ)/h
  have er : (0:ℝ) < e := by exact_mod_cast ep
  have ur : (1:ℝ) ≤ U := by exact_mod_cast (show 1 ≤ U by omega)
  have eu : (e:ℝ)^3*(U:ℝ)^2 ≤ N := by
    rcases mem_insert.mp em with one|ee
    · simpa [one,N] using scale
    · exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ er.le (rare e ee) 3) (by positivity)).trans cut
  have e3 : (e:ℝ)^3 ≤ N := by
    have u2 : 1 ≤ (U:ℝ)^2 := by
      nlinarith only [ur,sq_nonneg ((U:ℝ)-1)]
    exact (le_mul_of_one_le_right (by positivity) u2).trans eu
  have p2 : P₀^2*(e:ℝ) ≤ N := by
    by_cases le : (e:ℝ) ≤ P₀
    · calc
        _ ≤ P₀^2*P₀ := mul_le_mul_of_nonneg_left le (sq_nonneg _)
        _ = P₀^3 := by ring
        _ ≤ N := pcut
    · calc
        _ ≤ (e:ℝ)^2*e := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ pn (le_of_not_ge le) 2) er.le
        _ = (e:ℝ)^3 := by ring
        _ ≤ N := e3
  have eq : (M:ℝ)/↑(h*e) = N/(e:ℝ) := by
    dsimp [N]
    push_cast
    rw [div_div]
  rw [eq]
  rcases le_total P₀ ((e:ℝ)*U) with le|le
  · rw [max_eq_right le]
    apply (le_div_iff₀ er).mpr
    convert eu using 1 <;> ring
  · rw [max_eq_left le]
    exact (le_div_iff₀ er).mpr p2

/-- §8: actual first-rare payment from product-bounded second labels or long saturated labels. -/
theorem slow_actual_profile_boundary_from_labels
    (A E G Q : Finset ℕ) (rows P : ℕ → Finset ℕ)
    (s M h U : ℕ) (ell c ξ : ℝ) (z Y Y₀ core : ℕ → ℝ)
    (labelG : ℕ → ℕ) (label : ℕ → ℕ → ℕ)
    (hp : 0 < h) (hu : 2 ≤ U) (vl : 20 ≤ Real.log (U:ℝ))
    (el : 21 ≤ ell) (cn : 0 ≤ c) (cu : c ≤ 1) (xp : 0 ≤ ξ)
    (pr : ∀ e ∈ E, e.Prime)
    (copE : ∀ e ∈ insert 1 E, h.Coprime e)
    (ep : ∀ e ∈ insert 1 E, 0 < e)
    (zn : ∀ q, 0 ≤ z q)
    (srcG : G ⊆ window 0 M)
    (src : ∀ e ∈ insert 1 E, rows e ⊆ window 0 M)
    (subG : G ⊆ A)
    (rowEq : ∀ e ∈ insert 1 E, rows e =
      (A \ G).filter (fun a => e ∣ a ∧
        ∀ q ∈ E.filter (fun q => e=1 ∨ q<e), ¬q ∣ a))
    (assG : ∀ a ∈ G, labelG a ∈ Q ∧ h*labelG a ∣ a ∧
      ∀ p ∈ primesTo U, ¬p ∣ a/h)
    (freeG : ∀ q ∈ Q, ∀ p ∈ primesTo U, ¬p ∣ q)
    (lenG : ∀ q ∈ Q, Real.exp (200*ell*Real.log (U:ℝ)) ≤ (M:ℝ)/↑(h*q))
    (upperG : ∀ a ∈ G, Y a ≤ c+z (labelG a)+1+ξ)
    (coreN : ∀ e ∈ insert 1 E, 0 ≤ core e)
    (prof : ∀ e ∈ insert 1 E, ∀ a ∈ rows e,
      h*e ∣ a ∧ ∀ p ∈ primesTo U, ¬p ∣ a/h)
    (copP : ∀ e ∈ insert 1 E, ∀ q ∈ P e, (h*e).Coprime q)
    (assU : ∀ e ∈ insert 1 E, core e < 1 → ∀ a ∈ rows e,
      label e a ∈ P e ∧ h*(e*label e a) ∣ a)
    (upperS : ∀ e ∈ insert 1 E, 1 ≤ core e → ∀ a ∈ rows e,
      Y a ≤ core e+((P e).filter (· ∣ a)).sum z+1)
    (upperU : ∀ e ∈ insert 1 E, core e < 1 → ∀ a ∈ rows e,
      Y a ≤ core e+z (label e a)+1+ξ)
    (free : ∀ e ∈ insert 1 E, ∀ d ∈ insert 1 (P e), ∀ p ∈ primesTo U, ¬p ∣ e*d)
    (K P₀ : ℝ) (mp : 0 < M) (kp : 0 ≤ K) (pn : 0 ≤ P₀)
    (rare : ∀ q ∈ E, q.Prime ∧ U < q ∧ (q:ℝ) ≤ K ∧ ¬q ∣ h)
    (regular : ∀ e ∈ insert 1 E, ∀ d ∈ P e, d.Prime ∧ d ∉ E)
    (cut : K^3*(U:ℝ)^2 ≤ (M:ℝ)/h)
    (scale : (U:ℝ)^2 ≤ (M:ℝ)/h)
    (pcut : P₀^3 ≤ (M:ℝ)/h)
    (sieve : Real.exp (200*ell*Real.log (U:ℝ)) ≤ P₀)
    (labels : ∀ e ∈ insert 1 E, ∀ d ∈ insert 1 (P e),
      h*e*d^2 ≤ M ∨
        (e≠1 ∧ max P₀ ((e:ℝ)*U) ≤ (M:ℝ)/↑(h*(e*d)))) :
    let I := (window s M).filter (fun b => h ∣ b ∧ ∀ p ∈ primesTo U, ¬p ∣ b/h)
    let R := fun e : ℕ => E.filter (fun q => e=1 ∨ q<e)
    let B := fun e : ℕ => I.filter (fun b => e ∣ b ∧ ∀ q ∈ R e, ¬q ∣ b)
    let C := Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
    let ε := 5*Real.exp (9/10)*Real.exp (-90*ell) + 72*C*reciprocalMass E
    ε ≤ 1/2 →
    (∀ b ∈ I, c ≤ Y₀ b ∧ Y₀ b+(Q.filter (· ∣ b)).sum z ≤ Y b) →
    (∀ e ∈ insert 1 E, ∀ b ∈ B e, core e+((P e).filter (· ∣ b)).sum z ≤ Y₀ b) →
    (∑ a ∈ A, max (Y a-2) 0) ≤
      (1+4*ε)*(∑ b ∈ I, max (Y b-1) 0)+
        ξ*(A.card:ℝ) := by
  classical
  have up : 0 < U := by omega
  have dp (e : ℕ) (he : e ∈ insert 1 E) (d : ℕ) (hd : d ∈ insert 1 (P e)) :
      0 < d := by
    rcases mem_insert.mp hd with one|dd
    · simp [one]
    · exact (regular e he d dd).1.pos
  have threshold (e : ℕ) (he : e ∈ insert 1 E) :
      (max P₀ ((e:ℝ)*U))^2 ≤ (M:ℝ)/↑(h*e) :=
    slow_boundary_profile_threshold E M h U e K P₀ (ep e he) up pn he
      (fun q hq => (rare q hq).2.2.1) cut scale pcut
  have len : ∀ e ∈ insert 1 E, ∀ d ∈ insert 1 (P e),
      Real.exp (200*ell*Real.log (U:ℝ)) ≤ (M:ℝ)/↑(h*(e*d)) := by
    intro e he d hd
    have geo := slow_boundary_label_bank_geometry E (P e) M h U e d K
      (max P₀ ((e:ℝ)*U)) mp hp up kp (le_trans pn (le_max_left _ _))
      he hd rare (regular e he) cut scale (threshold e he) (by
        rcases labels e he d hd with prod|room
        · exact Or.inl prod
        · exact Or.inr ⟨room.1,by simpa only [max_assoc,max_self] using room.2⟩)
    exact sieve.trans ((le_max_left _ _).trans geo.1)
  have long0 : ∀ e ∈ insert 1 E, ∀ d ∈ insert 1 (P e), e=1 →
      (M:ℝ)/h ≤ ((M:ℝ)/↑(h*(e*d)))^2 := by
    intro e he d hd one
    rcases labels e he d hd with prod|room
    · have geo := slow_boundary_second_label_quotient M h e d
        (max P₀ ((e:ℝ)*U)) hp (ep e he) (dp e he d hd) prod
        (le_trans pn (le_max_left _ _)) (threshold e he)
      simpa [one] using geo.1
    · exact (room.1 one).elim
  have long1 : ∀ e ∈ insert 1 E, ∀ d ∈ insert 1 (P e), e≠1 →
      (e:ℝ)*U ≤ (M:ℝ)/↑(h*(e*d)) ∨
      (M:ℝ)/↑(h*e) ≤ ((M:ℝ)/↑(h*(e*d)))^2 := by
    intro e he d hd _
    rcases labels e he d hd with prod|room
    · exact Or.inr (slow_boundary_second_label_quotient M h e d
        (max P₀ ((e:ℝ)*U)) hp (ep e he) (dp e he d hd) prod
        (le_trans pn (le_max_left _ _)) (threshold e he)).1
    · exact Or.inl ((le_max_right _ _).trans room.2)
  exact slow_actual_profile_boundary_partition A E G Q rows P s M h U
    ell c ξ z Y Y₀ core labelG label hp hu vl el cn cu xp pr copE ep zn
    srcG src subG rowEq assG freeG lenG upperG coreN prof copP assU upperS upperU
    free len K mp kp rare regular cut scale long0 long1

/-- §11: turn an integer counterexample into a capped dual witness whose
actual deficit grows and is at most the original endpoint plus log(16/ε).
The extended-range dual input is still required; this is not the final theorem. -/
theorem slow_integer_of_capped_extended_range (ε : ℝ) (ep : 0 < ε) (eu : ε ≤ 1)
    (dual : ∀ᶠ t : ℝ in Filter.atTop, ∀ (s M : ℕ) (B : Finset ℕ) (z : ℕ → ℝ),
      B ⊆ window 0 M → 2*B.card ≤ M → B.Nonempty →
      t = Real.log ((M:ℝ)/B.card) →
      t ≤ 2*Real.log (Real.log M)+Real.log (16/ε) →
      (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) →
      objective B (window s M) (cappedLoad (primesTo M)
        (fun p j => min (z p*(j:ℝ)) 1)) ≤ (2+ε/4)*B.card) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ᶠ t : ℝ in Filter.atTop,
      ∀ (s M : ℕ) (A : Finset ℕ), A.card = n → 4*n ≤ M →
      A ⊆ window 0 M → t = Real.log ((M:ℝ)/n) →
      t ≤ 2*Real.log (Real.log M) →
      (tau A (window s M):ℝ) ≤ (2+ε)*n := by
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.1 dual
  filter_upwards [slow_integer_obstruction ε ep eu, eventually_gt_atTop 0] with n hn np
  filter_upwards [eventually_ge_atTop T] with t ht
  intro s M A size wide src te range
  by_contra! bad
  have bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M := by
    intro a ha
    obtain ⟨lo,hi⟩ := mem_Ioc.mp (src ha)
    exact ⟨lo,by simpa using hi⟩
  obtain ⟨B,bs,low,z,price,gap⟩ := hn A M s size wide bounds bad
  have bn : B.card ≤ n := by rw [← size]; exact card_le_card bs
  have nr : (0:ℝ) < n := by exact_mod_cast np
  have mr : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have br : (0:ℝ) < B.card := lt_of_lt_of_le (by positivity : 0 < ε*(n:ℝ)/16) low
  have bp : 0 < B.card := by exact_mod_cast br
  have bn' : (B.card:ℝ) ≤ n := by exact_mod_cast bn
  have logUpper := Real.log_le_log br bn'
  have logLower := Real.log_le_log (show 0 < ε*(n:ℝ)/16 by positivity) low
  rw [Real.log_div (mul_ne_zero ep.ne' nr.ne') (by norm_num : (16:ℝ) ≠ 0),
    Real.log_mul ep.ne' nr.ne'] at logLower
  have eqB : Real.log ((M:ℝ)/B.card) = Real.log (M:ℝ)-Real.log (B.card:ℝ) :=
    Real.log_div mr.ne' br.ne'
  have eqN : t = Real.log (M:ℝ)-Real.log (n:ℝ) := te.trans (Real.log_div mr.ne' nr.ne')
  have eqC : Real.log (16/ε) = Real.log 16-Real.log ε :=
    Real.log_div (by norm_num) ep.ne'
  have lower : T ≤ Real.log ((M:ℝ)/B.card) := by
    linarith only [ht,eqB,eqN,logUpper]
  have upper : Real.log ((M:ℝ)/B.card) ≤
      2*Real.log (Real.log M)+Real.log (16/ε) := by
    linarith only [range,eqB,eqN,eqC,logLower]
  exact (not_lt_of_ge (hT _ lower s M B z (bs.trans src) (by omega)
    (card_pos.mp bp) rfl upper price)) gap

/-- §8: on an actually overloaded expanded unsaturated row, the second
largest regular prime is a genuine dividing label, has the product-bounded
quotient required by the sieve, and pays the excess after the regular bound. -/
theorem slow_boundary_actual_second_label
    (D G : Finset ℕ) (M a h e : ℕ) (z : ℕ → ℝ) (c ξ : ℝ)
    (hp : 0 < h) (ep : 0 < e) (ap : 0 < a) (ab : a ≤ M)
    (sub : D ⊆ G) (pr : ∀ p ∈ G, p.Prime)
    (price : ∀ p ∈ G, z p ≤ 1) (cu : c < 1)
    (over : 2 < c+D.sum z)
    (div : h*e*D.prod id ∣ a)
    (second : ∀ (p r : ℕ) (J : List ℕ), p ∈ G →
      (∀ q ∈ J, q ∈ G ∧ q ≤ r) → p*J.prod*r ≤ M →
      z p+(J.map z).sum ≤ 1+ξ) :
    ∃ q ∈ D, h*(e*q) ∣ a ∧ h*e*q^2 ≤ M ∧
      c+D.sum z ≤ c+z q+1+ξ := by
  classical
  have sm : D.sum z ≤ (D.card:ℝ) := by
    calc
      _ ≤ ∑ p ∈ D, (1:ℝ) := sum_le_sum fun p pp => price p (sub pp)
      _ = _ := by simp
  have cards : 2 ≤ D.card := by
    by_contra! h
    have hc : (D.card:ℝ) ≤ 1 := by exact_mod_cast (show D.card ≤ 1 by omega)
    linarith
  have size := (Nat.le_of_dvd ap div).trans ab
  have he : 1 ≤ h*e := Nat.mul_pos hp ep
  have dsize : D.prod id ≤ M := by
    have hh := Nat.mul_le_mul_right (D.prod id) he
    exact (by simpa only [one_mul] using hh : D.prod id ≤ h*e*D.prod id).trans size
  obtain ⟨q,qD,qsq,load⟩ := slow_regular_second_label_selection D G M z ξ sub
    (fun p pp => (pr p (sub pp)).pos) cards dsize second
  have dvdq : h*(e*q) ∣ a := by
    simpa only [mul_assoc] using
      (Nat.mul_dvd_mul_left (h*e) (dvd_prod_of_mem id qD)).trans div
  refine ⟨q,qD,dvdq,(Nat.mul_le_mul_left (h*e) qsq).trans size,?_⟩
  linarith only [load]

/-- §8: after rare-anchor exclusion the actual large rare divisor has a long
bank and the regular load is at most one plus the regular-bound error. -/
theorem slow_boundary_actual_large_label
    (D G : Finset ℕ) (M a h e U : ℕ) (z : ℕ → ℝ)
    (c ξ R T : ℝ)
    (hp : 0 < h) (ep : 0 < e) (ap : 0 < a) (ab : a ≤ M)
    (up : 1 ≤ U) (xn : 0 ≤ ξ) (tn : 0 ≤ T)
    (sub : D ⊆ G) (pr : ∀ p ∈ G, p.Prime)
    (cu : c < 1) (ze : z e ≤ 1) (over : 2 < c+z e+D.sum z)
    (div : h*e*D.prod id ∣ a)
    (reserve : (U:ℝ)^2 ≤ R)
    (space : (e:ℝ)*((D.prod id:ℕ):ℝ)*R ≤ (M:ℝ)/h)
    (large : (M:ℝ)/h < (e:ℝ)^3*(U:ℝ)^2)
    (excluded : ∀ p ∈ D,
      ((M:ℝ)/h)*(p:ℝ) < ((D.prod id:ℕ):ℝ)^2*R)
    (threshold : T^2 ≤ (M:ℝ)/h)
    (second : ∀ (p r : ℕ) (J : List ℕ), p ∈ G →
      (∀ q ∈ J, q ∈ G ∧ q ≤ r) → p*J.prod*r ≤ M →
      z p+(J.map z).sum ≤ 1+ξ) :
    h*e ∣ a ∧ T ≤ (M:ℝ)/↑(h*e) ∧ c+z e+D.sum z ≤ c+z e+1+ξ := by
  classical
  have ne : D.Nonempty := by
    by_contra hn
    have eq : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [eq,sum_empty] at over
    linarith
  let p := D.max' ne
  have pm : p ∈ D := max'_mem D ne
  let d : ℝ := (D.prod id:ℕ)
  let N := (M:ℝ)/h
  have dp : 0 < d := by
    dsimp only [d]
    exact_mod_cast (prod_pos (fun q hq => (pr q (sub hq)).pos) : 0 < D.prod id)
  have er : (0:ℝ) < e := by exact_mod_cast ep
  have ur : (1:ℝ) ≤ U := by exact_mod_cast up
  have pp : (1:ℝ) ≤ p := by exact_mod_cast (pr p (sub pm)).one_le
  have rn : 0 ≤ R := (sq_nonneg _).trans reserve
  have escape : (e:ℝ)*p < d := by
    apply lt_of_not_ge
    intro bad
    have mul := mul_le_mul_of_nonneg_right space (show (0:ℝ) ≤ p by linarith)
    have bd := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right bad dp.le) rn
    have ex := excluded p pm
    change (e:ℝ)*d*R ≤ N at space
    change N*(p:ℝ) < d^2*R at ex
    change (e:ℝ)*d*R*(p:ℝ) ≤ N*(p:ℝ) at mul
    nlinarith only [mul,bd,ex]
  have sp : (e:ℝ)*d*(U:ℝ)^2 ≤ N :=
    (mul_le_mul_of_nonneg_left reserve (mul_pos er dp).le).trans space
  have geo := slow_large_rare_boundary N (e:ℝ) d (p:ℝ) (U:ℝ)
    er pp ur sp large escape
  have below : ∀ q ∈ D, q ≤ e := by
    intro q hq
    have qp : (q:ℝ) ≤ p := by exact_mod_cast le_max' D q hq
    exact_mod_cast (qp.trans geo.1.le)
  have size := (Nat.le_of_dvd ap div).trans ab
  have fit : e*D.prod id ≤ M := by
    calc
      _ = 1*(e*D.prod id) := by simp
      _ ≤ h*(e*D.prod id) := Nat.mul_le_mul_right _ hp
      _ = h*e*D.prod id := by ring
      _ ≤ M := size
  have load := slow_regular_load_with_reserved_prime D G M e z ξ sub xn below fit second
  have prod : h*1*e^2 ≤ M := by
    have hr : (0:ℝ) < h := by exact_mod_cast hp
    have b := (lt_div_iff₀ hr).mp geo.2.1
    have b' : (h:ℝ)*1*(e:ℝ)^2 ≤ M := by nlinarith only [b]
    exact_mod_cast b'
  have len := slow_boundary_second_label_quotient M h 1 e T hp (by decide) ep
    prod tn (by simpa using threshold)
  refine ⟨(dvd_mul_right (h*e) (D.prod id)).trans div,?_,?_⟩
  · simpa using len.2
  · linarith only [load]
end
end Erdos708
