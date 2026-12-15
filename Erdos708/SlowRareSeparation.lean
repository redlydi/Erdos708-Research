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
    (sn : 0 ≤ s) (su : s < 1) (sp : 0 < σ) (over : 2+2*σ < s+S.sum z) :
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
        refine ⟨{p},{q},by simp [ne,Ne.symm ne],by simpa using eq.symm,by simp,by simp,?_⟩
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


/-- §7: actual source multiplicity when at least one omitted rare prime
has quotient length at least U. Summing the upper sieve bounds costs
the reciprocal mass of the rare pool, not its cardinality. -/
theorem slow_rare_actual_multiplicity :
    ∃ C : ℝ, 0 < C ∧ ∀ (M U h d : ℕ) (E T : Finset ℕ),
      2 ≤ U → 0 < h → 0 < d →
      (∀ q ∈ primesTo U, ¬q ∣ d) →
      (∀ e ∈ E, e.Prime ∧ U < e) →
      (∀ a ∈ T, a ∈ window 0 M ∧ (∀ q ∈ primesTo U, ¬q ∣ a/h) ∧
        ∃ e ∈ E, h*(d*e) ∣ a ∧ U*(h*(d*e)) ≤ M) →
      (T.card:ℝ) ≤ C*((M:ℝ)/(h*d:ℕ))*
        (∏ q ∈ primesTo U, (1-1/(q:ℝ)))*reciprocalMass E := by
  classical
  obtain ⟨C,cp,upper⟩ := selberg_short_window_mertens
  refine ⟨C,cp,?_⟩
  intro M U h d E T hu hp dp free pr assigned
  let V := ∏ q ∈ primesTo U, (1-1/(q:ℝ))
  let F := E.filter (fun e => U*(h*(d*e)) ≤ M)
  let banks := fun e => (window 0 M).filter
    (fun a => h*(d*e) ∣ a ∧ ∀ q ∈ primesTo U, ¬q ∣ a/h)
  have vn : 0 ≤ V := by
    apply prod_nonneg
    intro q hq
    have r : (2:ℝ) ≤ q := by exact_mod_cast (mem_filter.mp hq).2.two_le
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  have cover : T ⊆ F.biUnion banks := by
    intro a ha
    obtain ⟨aw,clean,e,he,ed,room⟩ := assigned a ha
    exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,room⟩,mem_filter.mpr ⟨aw,ed,clean⟩⟩
  have each (e : ℕ) (he : e ∈ F) :
      ((banks e).card:ℝ) ≤ C*((M:ℝ)/(h*d:ℕ))*V*(1/(e:ℝ)) := by
    obtain ⟨ee,room⟩ := mem_filter.mp he
    obtain ⟨ep,eu⟩ := pr e ee
    have de : 0 < d*e := Nat.mul_pos dp ep.pos
    have no (q : ℕ) (hq : q ∈ primesTo U) : ¬q ∣ d*e := by
      intro qde
      have qp := (mem_filter.mp hq).2
      have qu : q ≤ U := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hq).1)
      rcases qp.dvd_mul.mp qde with qd|qe
      · exact free q hq qd
      · have eq := (Nat.prime_dvd_prime_iff_eq qp ep).mp qe
        exact (not_lt_of_ge qu) (eq ▸ eu)
    have len : (U:ℝ) ≤ (M:ℝ)/(h*(d*e):ℕ) := by
      apply (le_div_iff₀ (by exact_mod_cast Nat.mul_pos hp de : (0:ℝ)<(h*(d*e):ℕ))).mpr
      exact_mod_cast room
    have q := anchor_exact_profile_quotient 0 M h (d*e) (primesTo U) hp de
      (fun p hq => (mem_filter.mp hq).2) no
    simp only [Nat.zero_div,zero_add] at q
    have a := upper 0 ((M:ℝ)/(h*(d*e):ℕ)) (U:ℝ) (by norm_num) (by exact_mod_cast hu) len
    simp only [Nat.floor_zero,zero_add,Nat.floor_div_eq_div,Nat.floor_natCast] at a
    rw [← q] at a
    refine a.trans_eq ?_
    dsimp [V]
    push_cast
    ring
  have card : (T.card:ℝ) ≤ ∑ e ∈ F, ((banks e).card:ℝ) := by
    exact_mod_cast (card_le_card cover).trans (Finset.card_biUnion_le (s := F) (t := banks))
  calc
    _ ≤ ∑ e ∈ F, C*((M:ℝ)/(h*d:ℕ))*V*(1/(e:ℝ)) := card.trans (sum_le_sum each)
    _ = C*((M:ℝ)/(h*d:ℕ))*V*∑ e ∈ F, 1/(e:ℝ) := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
      (by positivity)

end
end Erdos708
