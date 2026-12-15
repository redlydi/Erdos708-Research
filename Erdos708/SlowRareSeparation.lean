import Erdos708.AnalyticFiniteInputs

namespace Erdos708
open Finset
noncomputable section

/-- §7: seed two different blocks with distinct rare factors. The
greedy smaller-product insertion retains a root in each block and
therefore a saturated anchor omitting a rare factor. -/
theorem slow_rare_seeded_anchor (S E : Finset ℕ) (z : ℕ → ℝ)
    (p q N : ℕ) (s σ : ℝ)
    (ps : p ∈ S) (qs : q ∈ S) (pe : p ∈ E) (qe : q ∈ E) (ne : p ≠ q)
    (pos : ∀ i ∈ S, 0 < i) (size : S.prod id ≤ N)
    (su : s < 1) (sp : 0 < σ) (over : 2+2*σ < s+S.sum z) :
    ∃ D ⊆ S, ∃ r ∈ D, ∃ e ∈ E, e ∈ S \ D ∧
      1+σ < s+D.sum z ∧ (D.prod id)^2 ≤ N*r := by
  classical
  have aux (R : Finset ℕ) (ps : p ∈ R) (qs : q ∈ R)
      (pos : ∀ i ∈ R, 0 < i) :
      ∃ G T : Finset ℕ, Disjoint G T ∧ G ∪ T = R ∧ p ∈ G ∧ q ∈ T ∧
        (∃ i ∈ G, G.prod id ≤ T.prod id*i) ∧
        (∃ i ∈ T, T.prod id ≤ G.prod id*i) := by
    induction R using Finset.strongInduction with
    | H R ih =>
      by_cases other : ∃ a ∈ R, a ≠ p ∧ a ≠ q
      · obtain ⟨a,ha,ap,aq⟩ := other
        obtain ⟨G,T,dis,un,pg,qt,⟨i,ig,gi⟩,⟨j,jt,tj⟩⟩ :=
          ih (R.erase a) (erase_ssubset ha)
            (mem_erase.mpr ⟨Ne.symm ap,ps⟩) (mem_erase.mpr ⟨Ne.symm aq,qs⟩)
            (fun v hv => pos v (mem_of_mem_erase hv))
        have out : a ∉ G ∪ T := by rw [un]; simp
        have ag : a ∉ G := fun h => out (mem_union_left T h)
        have at' : a ∉ T := fun h => out (mem_union_right G h)
        have monoG : G.prod id ≤ (insert a G).prod id := by
          rw [prod_insert ag]
          exact Nat.le_mul_of_pos_left _ (pos a ha)
        have monoT : T.prod id ≤ (insert a T).prod id := by
          rw [prod_insert at']
          exact Nat.le_mul_of_pos_left _ (pos a ha)
        rcases le_total (G.prod id) (T.prod id) with le | le
        · refine ⟨insert a G,T,disjoint_insert_left.mpr ⟨at',dis⟩,?_,
            mem_insert_of_mem pg,qt,⟨a,mem_insert_self _ _,?_⟩,⟨j,jt,?_⟩⟩
          · rw [insert_union,un,insert_erase ha]
          · rw [prod_insert ag]
            simpa only [Nat.mul_comm] using Nat.mul_le_mul_right a le
          · exact tj.trans (Nat.mul_le_mul_right j monoG)
        · refine ⟨G,insert a T,(disjoint_insert_left.mpr ⟨ag,dis.symm⟩).symm,?_,
            pg,mem_insert_of_mem qt,⟨i,ig,?_⟩,⟨a,mem_insert_self _ _,?_⟩⟩
          · rw [union_comm G (insert a T),insert_union,union_comm T G,un,insert_erase ha]
          · exact gi.trans (Nat.mul_le_mul_right i monoT)
          · rw [prod_insert at']
            simpa only [Nat.mul_comm] using Nat.mul_le_mul_right a le
      · have eq : R = {p,q} := by
          ext v
          simp only [mem_insert,mem_singleton]
          constructor
          · intro hv
            by_cases vp : v=p
            · exact Or.inl vp
            · by_cases vq : v=q
              · exact Or.inr vq
              · exact False.elim (other ⟨v,hv,vp,vq⟩)
          · rintro (rfl|rfl)
            · exact ps
            · exact qs
        refine ⟨{p},{q},by simp [ne],by simpa using eq.symm,by simp,by simp,?_⟩
        constructor
        · refine ⟨p,by simp,?_⟩
          simp only [prod_singleton,id_eq]
          exact Nat.le_mul_of_pos_left _ (pos q qs)
        · refine ⟨q,by simp,?_⟩
          simp only [prod_singleton,id_eq]
          exact Nat.le_mul_of_pos_left _ (pos p ps)
  obtain ⟨G,T,dis,un,pg,qt,⟨i,ig,gi⟩,⟨j,jt,tj⟩⟩ := aux S ps qs pos
  have gs : G ⊆ S := un ▸ subset_union_left
  have ts : T ⊆ S := un ▸ subset_union_right
  have split : G.sum z + T.sum z = S.sum z := by rw [← sum_union dis,un]
  have gg : (G.prod id)^2 ≤ N*i := by
    calc
      _ ≤ S.prod id*i := by
        rw [← un,prod_union dis,pow_two,Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ gi
      _ ≤ _ := Nat.mul_le_mul_right i size
  have tt : (T.prod id)^2 ≤ N*j := by
    calc
      _ ≤ S.prod id*j := by
        rw [← un,prod_union dis,Nat.mul_comm (G.prod id),pow_two,Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ tj
      _ ≤ _ := Nat.mul_le_mul_right j size
  by_cases sat : 1+σ < s+G.sum z
  · exact ⟨G,gs,i,ig,q,qe,mem_sdiff.mpr ⟨qs,fun h => Finset.disjoint_left.mp dis h qt⟩,sat,gg⟩
  · have sat' : 1+σ < s+T.sum z := by linarith
    exact ⟨T,ts,j,jt,p,pe,mem_sdiff.mpr ⟨ps,fun h => Finset.disjoint_left.mp dis pg h⟩,sat',tt⟩

end
end Erdos708
