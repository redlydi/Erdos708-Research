import Erdos708.CertificateBounds

namespace Erdos708
open Finset
noncomputable section

private theorem ordered_node (P : Finset ℕ) (x : ℕ → ℝ) (R c m s d : ℝ)
    (hs : s=1 ∨ s= -1) (hd : d=1 ∨ d= -1)
    (xp : ∀ i∈P,0≤x i) (xm : ∀ i∈P,x i≤m)
    (ord : ∀ i∈P,∀ j∈P,i≤j → x i≤x j)
    (mp : 0≤m) (room : s≠d → c≤R) :
    ∃ a : Finset ℕ → ℝ,
      (∀ D, a D≠0 → D⊆P ∧ c+D.sum x≤R) ∧
      (∀ D, |a D|≤1) ∧
      (∀ B⊆P, 0≤d*((if B=∅ then s else 0)-booleanValue a B)) ∧
      (¬(s=d ∧ R<c+m) → booleanValue a ∅=s) ∧
      (∀ B⊆P, B.Nonempty → ∀ u, (∀ i∈B,x i≤u) →
        c+B.sum x+u≤R → booleanValue a B=0) ∧
      (∀ B⊆P, c+B.sum x≤R →
        d*((if B=∅ then s else 0)-booleanValue a B)≤1 ∧
        (s*(-1:ℝ)^B.card≠d → booleanValue a B=(if B=∅ then s else 0))) := by
  classical
  induction P using Finset.induction_on_max generalizing c m s with
  | h0 =>
    by_cases stop : s=d ∧ R<c+m
    · refine ⟨fun _=>0,by simp,by simp,?_,?_,?_,?_⟩
      · intro B hb
        have e := subset_empty.mp hb
        subst B
        rcases hd with h|h <;> simp [booleanValue,stop.1,h]
      · exact fun h=>(h stop).elim
      · intro B hb bn
        exact (bn.ne_empty (subset_empty.mp hb)).elim
      · intro B hb _
        have e := subset_empty.mp hb
        subst B
        constructor
        · rcases hd with h|h <;> simp [booleanValue,stop.1,h]
        · simp [stop.1]
    · have cr : c≤R := by
        by_cases e : s=d
        · have h : c+m≤R := le_of_not_gt (fun h=>stop ⟨e,h⟩)
          linarith
        · exact room e
      let a : Finset ℕ → ℝ := fun D=>if D=∅ then s else 0
      have ev : booleanValue a ∅=s := by simp [booleanValue,a]
      refine ⟨a,?_,?_,?_,fun _=>ev,?_,?_⟩
      · intro D nz
        have e : D=∅ := by by_contra h; exact nz (if_neg h)
        subst D
        simp [cr]
      · intro D
        rcases hs with h|h <;> by_cases e : D=∅ <;> simp [a,h,e]
      · intro B hb
        have e := subset_empty.mp hb
        subst B
        simp [ev]
      · intro B hb bn
        exact (bn.ne_empty (subset_empty.mp hb)).elim
      · intro B hb _
        have e := subset_empty.mp hb
        subst B
        simp [ev]
  | @step i P hi ih =>
    have ni : i∉P := fun h=>lt_irrefl i (hi i h)
    by_cases stop : s=d ∧ R<c+m
    · refine ⟨fun _=>0,by simp,by simp,?_,?_,?_,?_⟩
      · intro B hb
        by_cases h : B=∅
        · rcases hd with e|e <;> simp [booleanValue,h,stop.1,e]
        · simp [booleanValue,h]
      · exact fun h=>(h stop).elim
      · simp [booleanValue]
      · intro B hb h
        by_cases e : B=∅
        · subst B
          constructor
          · rcases hd with e|e <;> simp [booleanValue,stop.1,e]
          · simp [stop.1]
        · simp [booleanValue,e]
    · have cr : c≤R := by
        by_cases e : s=d
        · have h : c+m≤R := le_of_not_gt (fun h=>stop ⟨e,h⟩)
          linarith
        · exact room e
      have xi := xp i (mem_insert_self _ _)
      have mi := xm i (mem_insert_self _ _)
      have mono (j : ℕ) (hj : j∈P) : x j≤x i :=
        ord j (mem_insert_of_mem hj) i (mem_insert_self _ _) (hi j hj).le
      have pp : ∀ j∈P,0≤x j := fun j hj=>xp j (mem_insert_of_mem hj)
      have mm : ∀ j∈P,x j≤m := fun j hj=>xm j (mem_insert_of_mem hj)
      have oo : ∀ j∈P,∀ k∈P,j≤k → x j≤x k :=
        fun j hj k hk=>ord j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)
      have hr : -s≠d → c+x i≤R := by
        intro hn
        have e : s=d := by
          rcases hs with h|h <;> rcases hd with k|k <;> first | linarith only [h,k] | exact (hn (by linarith only [h,k])).elim
        have h : c+m≤R := le_of_not_gt (fun h=>stop ⟨e,h⟩)
        linarith
      have sn : -s=1 ∨ -s= -1 := by rcases hs with h|h <;> simp [h]
      obtain ⟨a₀,s₀,n₀,g₀,e₀,z₀,f₀⟩ := ih c m s hs pp mm oo mp room
      obtain ⟨a₁,s₁,n₁,g₁,e₁,z₁,f₁⟩ := ih (c+x i) (x i) (-s) sn pp mono oo xi hr
      let a : Finset ℕ → ℝ := fun D=>if i∈D then a₁ (D.erase i) else a₀ D
      have ev₀ (B : Finset ℕ) (h : i∉B) : booleanValue a B=booleanValue a₀ B := by
        unfold booleanValue
        apply sum_congr rfl
        intro D hD
        exact if_neg (fun e=>h (mem_powerset.mp hD e))
      have ev₁ (B : Finset ℕ) (h : i∉B) : booleanValue a (insert i B)=
          booleanValue a₀ B+booleanValue a₁ B := by
        unfold booleanValue
        rw [sum_powerset_insert h]
        congr 1
        · apply sum_congr rfl
          intro D hD
          exact if_neg (fun e=>h (mem_powerset.mp hD e))
        · apply sum_congr rfl
          intro D hD
          have niD : i∉D := fun e=>h (mem_powerset.mp hD e)
          simp [a,niD]
      have lift₀ (B : Finset ℕ) (hb : B⊆insert i P) (h : i∉B) : B⊆P := by
        intro j hj
        rcases mem_insert.mp (hb hj) with e|e
        · exact (h (e ▸ hj)).elim
        · exact e
      have lift₁ (B : Finset ℕ) (hb : insert i B⊆insert i P) (h : i∉B) : B⊆P :=
        lift₀ B (fun j hj=>hb (mem_insert_of_mem hj)) h
      refine ⟨a,?_,?_,?_,?_,?_,?_⟩
      · intro D nz
        by_cases h : i∈D
        · have e := s₁ (D.erase i) (by simpa [a,h] using nz)
          have eD : insert i (D.erase i)=D := insert_erase h
          rw [← eD,sum_insert (not_mem_erase _ _)]
          exact ⟨insert_subset_insert _ e.1,by linarith only [e.2]⟩
        · have e := s₀ D (by simpa [a,h] using nz)
          exact ⟨e.1.trans (subset_insert _ _),e.2⟩
      · intro D
        by_cases h : i∈D
        · simpa [a,h] using n₁ (D.erase i)
        · simpa [a,h] using n₀ D
      · intro B hb
        by_cases h : i∈B
        · let E := B.erase i
          have nE : i∉E := not_mem_erase _ _
          have eq : insert i E=B := insert_erase h
          have es := lift₁ E (by rw [eq]; exact hb) nE
          have g := g₀ E es
          have g' := g₁ E es
          rw [← eq,ev₁ E nE]
          by_cases he : E=∅ <;> simp [he] at g g' ⊢ <;> nlinarith only [g,g']
        · rw [ev₀ B h]
          exact g₀ B (lift₀ B hb h)
      · intro _
        rw [ev₀ ∅ (not_mem_empty _)]
        exact e₀ stop
      · intro B hb bn u ub budget
        by_cases h : i∈B
        · let E := B.erase i
          have nE : i∉E := not_mem_erase _ _
          have eq : insert i E=B := insert_erase h
          have es := lift₁ E (by rw [eq]; exact hb) nE
          have uu := ub i h
          have be : c+x i+E.sum x+u≤R := by
            rw [← eq,sum_insert nE] at budget
            linarith
          have e₀' : booleanValue a₀ E=(if E=∅ then s else 0) := by
            by_cases e : E=∅
            · simpa [e] using e₀ stop
            · rw [if_neg e]
              exact z₀ E es (nonempty_iff_ne_empty.mpr e) u
                (fun j hj=>ub j (mem_erase.mp hj).2) (by linarith)
          have e₁' : booleanValue a₁ E=(if E=∅ then -s else 0) := by
            by_cases e : E=∅
            · have ns : ¬(-s=d ∧ R<c+x i+x i) := by
                intro h
                simp [e] at be
                linarith only [be,uu,h.2]
              simpa [e] using e₁ ns
            · rw [if_neg e]
              exact z₁ E es (nonempty_iff_ne_empty.mpr e) u
                (fun j hj=>ub j (mem_erase.mp hj).2) be
          rw [← eq,ev₁ E nE,e₀',e₁']
          by_cases e : E=∅ <;> simp [e]
        · rw [ev₀ B h]
          exact z₀ B (lift₀ B hb h) bn u ub budget
      · intro B hb budget
        by_cases h : i∈B
        · let E := B.erase i
          have nE : i∉E := not_mem_erase _ _
          have eq : insert i E=B := insert_erase h
          have es := lift₁ E (by rw [eq]; exact hb) nE
          have be : c+x i+E.sum x≤R := by
            rw [← eq,sum_insert nE] at budget
            linarith
          have e₀' : booleanValue a₀ E=(if E=∅ then s else 0) := by
            by_cases e : E=∅
            · simpa [e] using e₀ stop
            · rw [if_neg e]
              exact z₀ E es (nonempty_iff_ne_empty.mpr e) (x i)
                (fun j hj=>mono j (es hj)) (by linarith)
          obtain ⟨le,exactParity⟩ := f₁ E es be
          rw [← eq,ev₁ E nE,e₀',card_insert_of_not_mem nE]
          have ne : insert i E≠∅ := by simp
          rw [if_neg ne]
          constructor
          · by_cases e : E=∅ <;> simp [e] at le ⊢ <;> nlinarith only [le]
          · intro hh
            have hn : (-s)*(-1:ℝ)^E.card≠d := by
              intro e
              apply hh
              rw [pow_succ]
              linarith only [e]
            rw [exactParity hn]
            by_cases e : E=∅ <;> simp [e]
        · rw [ev₀ B h]
          exact f₀ B (lift₀ B hb h) budget

/-- Ordered upper and lower union polynomials, with the exact parity
table on every feasible face. Costs are ordered by the labels. -/
theorem ordered_stopping_parity (P : Finset ℕ) (x : ℕ → ℝ) (R : ℝ)
    (rp : 0≤R) (xp : ∀ i∈P,0≤x i)
    (ord : ∀ i∈P,∀ j∈P,i≤j → x i≤x j) :
    ( (∀ i∈P,x i≤R) → ∃ a : Finset ℕ → ℝ,
      (∀ D,a D≠0 → D.Nonempty ∧ D⊆P ∧ D.sum x≤R) ∧
      (∀ D,|a D|≤1) ∧
      (∀ B⊆P,(if B=∅ then 0 else 1)≤booleanValue a B) ∧
      (∀ B⊆P,B.sum x≤R → booleanValue a B≤(if B=∅ then 0 else 2) ∧
        ( (-1:ℝ)^B.card= -1 → booleanValue a B=1))) ∧
    (∃ b : Finset ℕ → ℝ,
      (∀ D,b D≠0 → D.Nonempty ∧ D⊆P ∧ D.sum x≤R) ∧
      (∀ D,|b D|≤1) ∧
      (∀ B⊆P,booleanValue b B≤(if B=∅ then 0 else 1)) ∧
      (∀ B⊆P,B.sum x≤R → 0≤booleanValue b B ∧
        (B.Nonempty → (-1:ℝ)^B.card=1 → booleanValue b B=1))) := by
  classical
  have build (d m : ℝ) (hd : d=1 ∨ d= -1) (mp : 0≤m)
      (xm : ∀ i∈P,x i≤m) (ns : ¬((-1:ℝ)=d ∧ R<0+m)) :
      ∃ a : Finset ℕ → ℝ,
        (∀ D,a D≠0 → D.Nonempty ∧ D⊆P ∧ D.sum x≤R) ∧ (∀ D,|a D|≤1) ∧
        (∀ B⊆P,0≤d*((if B=∅ then 0 else 1)-booleanValue a B)) ∧
        (∀ B⊆P,B.sum x≤R →
          d*((if B=∅ then 0 else 1)-booleanValue a B)≤1 ∧
          (-(-1:ℝ)^B.card≠d → booleanValue a B=(if B=∅ then 0 else 1))) := by
    obtain ⟨a,s,n,g,e,z,f⟩ := ordered_node P x R 0 m (-1) d (Or.inr rfl) hd xp xm ord mp (fun _=>rp)
    let b : Finset ℕ → ℝ := fun D=>if D=∅ then 0 else a D
    have e0 : a ∅= -1 := by simpa [booleanValue] using e ns
    have ev (B : Finset ℕ) : booleanValue b B=booleanValue a B+1 := by
      unfold booleanValue
      rw [← add_sum_erase _ _ (mem_powerset.mpr (empty_subset B)),
          ← add_sum_erase B.powerset a (mem_powerset.mpr (empty_subset B))]
      have eq : (∑ D∈B.powerset.erase ∅,b D)=∑ D∈B.powerset.erase ∅,a D :=
        sum_congr rfl fun D h=>if_neg (mem_erase.mp h).1
      rw [eq,e0]
      simp [b]
    refine ⟨b,?_,?_,?_,?_⟩
    · intro D h
      have ne : D≠∅ := by intro e; exact h (by simp [b,e])
      have hs := s D (by simpa [b,ne] using h)
      exact ⟨nonempty_iff_ne_empty.mpr ne,hs.1,by simpa using hs.2⟩
    · intro D
      by_cases h : D=∅ <;> simp [b,h,n]
    · intro B hb
      have e := g B hb
      rw [ev]
      by_cases h : B=∅ <;> simp [h] at e ⊢ <;> nlinarith only [e]
    · intro B hb h
      obtain ⟨le,par⟩ := f B hb (by simpa using h)
      rw [ev]
      constructor
      · by_cases e : B=∅ <;> simp [e] at le ⊢ <;> nlinarith only [le]
      · intro ne
        have eq := par (by simpa [neg_mul] using ne)
        by_cases e : B=∅ <;> simp [e] at eq ⊢ <;> linarith only [eq]
  constructor
  · intro all
    obtain ⟨a,s,n,g,f⟩ := build (-1) R (Or.inr rfl) rp all (by simp)
    refine ⟨a,s,n,?_,?_⟩
    · intro B hb
      have e := g B hb
      linarith only [e]
    · intro B hb h
      obtain ⟨le,par⟩ := f B hb h
      constructor
      · by_cases e : B=∅
        · subst B
          have a0 : a ∅=0 := by by_contra h; exact (s ∅ h).1.ne_empty rfl
          simp [booleanValue,a0]
        · simp [e] at le ⊢
          linarith
      · intro p
        have e : B≠∅ := by intro h; subst B; norm_num at p
        rw [par (by rw [p]; norm_num),if_neg e]
  · let m := P.sum x
    have mp : 0≤m := sum_nonneg xp
    have xm (i : ℕ) (hi : i∈P) : x i≤m := single_le_sum xp hi
    obtain ⟨b,s,n,g,f⟩ := build 1 m (Or.inl rfl) mp xm (by norm_num)
    refine ⟨b,s,n,?_,?_⟩
    · intro B hb
      have e := g B hb
      linarith only [e]
    · intro B hb h
      obtain ⟨le,par⟩ := f B hb h
      constructor
      · by_cases e : B=∅
        · subst B
          have a0 : b ∅=0 := by by_contra h; exact (s ∅ h).1.ne_empty rfl
          simp [booleanValue,a0]
        · simp [e] at le
          linarith
      · intro bn p
        rw [par (by rw [p]; norm_num),if_neg bn.ne_empty]

end
end Erdos708
