import Erdos708.RareRepeatPlacement

namespace Erdos708
open Finset

/-- Exact probability that two independent uniform list choices coincide. -/
noncomputable def listCollisionRisk {ι : Type*} (V : ι→Finset ℕ) (i j : ι) : ℝ :=
  ((V i∩V j).card:ℝ)/(((V i).card:ℝ)*(V j).card)

set_option maxHeartbeats 1000000 in
/-- Actual pairwise list conflicts, with the original 1/8 incidence budget.
No bound on the number of repeated labels or on arithmetic lcm is assumed. -/
theorem actual_list_conflict_placement {ι : Type*} [Fintype ι] [DecidableEq ι]
    (label : ι→ℕ) (V : ι→Finset ℕ)
    (pos : ∀ i,0<label i) (ne : ∀ i,(V i).Nonempty)
    (budget : ∀ i, ∑ j∈(univ : Finset ι).filter
      (fun j=>j≠i ∧ 1<(label i).gcd (label j)), listCollisionRisk V i j ≤ 1/8) :
    ∃ a : ι→ℕ,(∀ i,a i∈V i) ∧
      ∀ i j,i≠j→a i=a j→(label i).Coprime (label j) := by
  classical
  let rank : ι → Fin (Fintype.card ι) := Fintype.equivFin ι
  let J := ((univ : Finset ι)×ˢ(univ : Finset ι)).filter
    (fun e=>rank e.1<rank e.2 ∧ 1<(label e.1).gcd (label e.2))
  let p := fun e : ι×ι=>listCollisionRisk V e.1 e.2
  have nn (e : ι×ι) : 0≤p e := by dsimp [p,listCollisionRisk]; positivity
  have psym (e : ι×ι) : p e=p (e.2,e.1) := by
    simp [p,listCollisionRisk,inter_comm,mul_comm]
  have incident (i : ι) :
      (∑ e∈J.filter (fun e=>e.1=i∨e.2=i),p e)≤1/8 := by
    let E := J.filter (fun e=>e.1=i∨e.2=i)
    let other := fun e : ι×ι=>if e.1=i then e.2 else e.1
    let R := (univ : Finset ι).filter (fun j=>j≠i ∧ 1<(label i).gcd (label j))
    have maps : E.image other⊆R := by
      intro j hj
      obtain ⟨e,he,rfl⟩ := mem_image.mp hj
      have data := (mem_filter.mp (mem_filter.mp he).1).2
      rcases (mem_filter.mp he).2 with h|h
      · have ne : e.2≠i := fun eq=>data.1.ne (congrArg rank (h.trans eq.symm))
        change (other e)∈R
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        simpa [other,h] using And.intro ne data.2
      · have ne : e.1≠i := fun eq=>data.1.ne (congrArg rank (eq.trans h.symm))
        change (other e)∈R
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        simpa [other,ne,h,Nat.gcd_comm] using And.intro ne data.2
    have eqRisk (e : ι×ι) (he : e∈E) : p e=p (i,other e) := by
      rcases (mem_filter.mp he).2 with h|h
      · simp [p,other,h]
      · have ne : e.1≠i := fun eq=>(mem_filter.mp (mem_filter.mp he).1).2.1.ne (congrArg rank (eq.trans h.symm))
        simpa [other,ne,h] using psym e
    have inj : Set.InjOn other (↑E : Set _) := by
      intro e he f hf same
      have el := (mem_filter.mp (mem_filter.mp he).1).2.1
      have fl := (mem_filter.mp (mem_filter.mp hf).1).2.1
      rcases (mem_filter.mp he).2 with e1|e2 <;>
        rcases (mem_filter.mp hf).2 with f1|f2
      · exact Prod.ext (e1.trans f1.symm) (by simpa [other,e1,f1] using same)
      · have fn : f.1≠i := fun eq=>fl.ne (congrArg rank (eq.trans f2.symm))
        have eq : e.2=f.1 := by simpa [other,e1,fn] using same
        have h₁ : rank i < rank e.2 := by simpa only [e1] using el
        have h₂ : rank f.1 < rank i := by simpa only [f2] using fl
        rw [eq] at h₁
        exact False.elim (not_lt_of_ge h₁.le h₂)
      · have en : e.1≠i := fun eq=>el.ne (congrArg rank (eq.trans e2.symm))
        have eq : e.1=f.2 := by simpa [other,en,f1] using same
        have h₁ : rank i < rank f.2 := by simpa only [f1] using fl
        have h₂ : rank e.1 < rank i := by simpa only [e2] using el
        rw [← eq] at h₁
        exact False.elim (not_lt_of_ge h₁.le h₂)
      · have en : e.1≠i := fun eq=>el.ne (congrArg rank (eq.trans e2.symm))
        have fn : f.1≠i := fun eq=>fl.ne (congrArg rank (eq.trans f2.symm))
        exact Prod.ext (by simpa [other,en,fn] using same) (e2.trans f2.symm)
    change ∑ e∈E,p e≤_
    calc
      _ = ∑ e∈E,p (i,other e) := sum_congr rfl eqRisk
      _ = ∑ j∈E.image other,p (i,j) := (sum_image (f:=fun j=>p (i,j)) inj).symm
      _ ≤ ∑ j∈R,p (i,j) := sum_le_sum_of_subset_of_nonneg maps (fun j _ _=>nn _)
      _ ≤ _ := budget i
  have risk (e : ι×ι) (he : e∈J) : 0≤p e ∧ p e≤1/4 := by
    have one := single_le_sum (f:=p) (fun f _=>nn f)
      (mem_filter.mpr ⟨he,Or.inl rfl⟩ : e∈J.filter (fun f=>f.1=e.1∨f.2=e.1))
    exact ⟨nn e,one.trans ((incident e.1).trans (by norm_num))⟩
  have localBudget (e : ι×ι) (he : e∈J) :
      ∑ f∈J.filter (edgeMeets e),p f≤1/4 := by
    let L := J.filter (fun f=>f.1=e.1∨f.2=e.1)
    let R := J.filter (fun f=>f.1=e.2∨f.2=e.2)
    have inc : J.filter (edgeMeets e)⊆L∪R := by
      intro f hf
      obtain ⟨fj,meet⟩ := mem_filter.mp hf
      rcases meet with h|h|h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨fj,Or.inl h.symm⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨fj,Or.inr h.symm⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨fj,Or.inl h.symm⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨fj,Or.inr h.symm⟩)
    have sub := sum_le_sum_of_subset_of_nonneg inc (fun f _ _=>nn f)
    have un := sum_union_inter (s₁:=L) (s₂:=R) (f:=p)
    have nonneg : 0≤∑ f∈L∩R,p f := sum_nonneg (fun f _=>nn f)
    linarith only [sub,un,nonneg,incident e.1,incident e.2]

  have ratio (e : ι×ι) (he : e∈J) :
      ((V e.1∩V e.2).card:ℝ)≤p e*((V e.1).card:ℝ)*(V e.2).card := by
    have h₁ : (0:ℝ)<(V e.1).card := by exact_mod_cast card_pos.mpr (ne e.1)
    have h₂ : (0:ℝ)<(V e.2).card := by exact_mod_cast card_pos.mpr (ne e.2)
    apply le_of_eq
    dsimp [p,listCollisionRisk]
    rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt (mul_pos h₁ h₂))]
  obtain ⟨a,assign,free⟩ := independent_list_local_lemma V J ne
    (fun e he eq=>(mem_filter.mp he).2.1.ne (congrArg rank eq)) p risk ratio localBudget
  refine ⟨a,assign,?_⟩
  intro i j ij eq
  change (label i).gcd (label j)=1
  apply Classical.byContradiction
  intro no
  have gt : 1<(label i).gcd (label j) := by
    have gp := Nat.gcd_pos_of_pos_left (label j) (pos i)
    omega
  rcases lt_or_gt_of_ne (show rank i≠rank j from fun h=>ij ((Fintype.equivFin ι).injective h)) with h|h
  · exact free (i,j) (mem_filter.mpr ⟨by simp,h,gt⟩) eq
  · exact free (j,i) (mem_filter.mpr ⟨by simp,h,by rwa [Nat.gcd_comm]⟩) eq.symm

/-- Two separate pair occurrences for every nonreserved source modulus. -/
def fourPrimeTasks (A : Finset ℕ) (a₀ : ℕ) : Finset (ℕ×Bool) :=
  (A.erase a₀) ×ˢ univ

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
/-- Lemma B, including the actual indexed split, reserve, divisibility and
number of distinct interval points. Works also for repeated pair labels. -/
theorem tau_le_four_prime_list_criterion (A : Finset ℕ) (s M b a₀ : ℕ)
    (u v : ℕ→ℕ) (ha₀ : a₀∈A)
    (bounds : ∀ a∈A,0<a ∧ a≤M)
    (split : ∀ a∈A,a=u a*v a)
    (reserve : b∈window s M) (rdvd : a₀∣b)
    (V : fourPrimeTasks A a₀→Finset ℕ)
    (ne : ∀ i,(V i).Nonempty)
    (place : ∀ i x,x∈V i→x∈window s M ∧ x≠b ∧
      splitLabel u v i.val∣x)
    (risk : ∀ i, ∑ j∈(univ : Finset (fourPrimeTasks A a₀)).filter
      (fun j=>j≠i ∧ 1<(splitLabel u v i.val).gcd (splitLabel u v j.val)),
      listCollisionRisk V i j ≤ 1/8) :
    tau A (window s M) ≤ 2*A.card-1 := by
  classical
  let S := fourPrimeTasks A a₀
  let label : S→ℕ := fun i=>splitLabel u v i.val
  have ac (i : S) : i.val.1∈A :=
    mem_of_mem_erase (mem_product.mp (show i.val∈(A.erase a₀)×ˢ(univ : Finset Bool) from i.property)).1
  have lp (i : S) : 0<label i := by
    have hp : 0<u i.val.1*v i.val.1 := by
      rw [← split i.val.1 (ac i)]
      exact (bounds _ (ac i)).1
    cases e : i.val.2
    · simpa [label,splitLabel,e] using Nat.pos_of_mul_pos_left hp
    · simpa [label,splitLabel,e] using Nat.pos_of_mul_pos_right hp
  have risk' : ∀ i : S, ∑ j∈(univ : Finset S).filter
      (fun j=>j≠i ∧ 1<(label i).gcd (label j)), listCollisionRisk V i j ≤ 1/8 := by
    intro i
    simpa only [label] using risk i
  obtain ⟨a,ha,cp⟩ := actual_list_conflict_placement label V lp ne risk'
  have prodS : S.prod (splitLabel u v) = (A.erase a₀).prod id := by
    unfold S fourPrimeTasks
    rw [prod_product]
    apply prod_congr rfl
    intro x hx
    simpa [splitLabel,mul_comm] using (split x (mem_of_mem_erase hx)).symm
  have source : A.prod id = a₀*(∏ i : S,label i) := by
    rw [show (∏ i : S,label i)=S.prod (splitLabel u v) by exact prod_coe_sort S (splitLabel u v),prodS]
    exact (mul_prod_erase A id ha₀).symm
  have total : S.card+1=2*A.card-1 := by
    have ap := card_pos.mpr (show A.Nonempty from ⟨a₀,ha₀⟩)
    change ((A.erase a₀)×ˢ(univ : Finset Bool)).card+1=2*A.card-1
    rw [card_product,card_erase_of_mem ha₀]
    simp only [card_univ,Fintype.card_bool]
    omega
  apply tau_le_coprime_assignment A s M b a₀ (univ : Finset S) label a [] bounds reserve rdvd
  · intro i hi
    exact place i _ (ha i)
  · intro i hi j hj hij eq
    exact cp i j hij eq
  · simpa only [List.prod_nil,mul_one] using source.dvd
  · simp only [card_univ,Fintype.card_coe,List.length_nil,add_zero]
    omega
  · simp

end Erdos708
