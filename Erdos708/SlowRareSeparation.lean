import Erdos708.AnalyticFiniteInputs
import Erdos708.SlowAnchorBanks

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


/-- §7: actual rare-omission expansion with long common-root banks. -/
theorem slow_rare_anchor_expansion :
    ∃ C : ℝ, 0 < C ∧ ∀ (s M h U G N p R : ℕ) (η : ℝ)
      (P E : Finset ℕ) (F : Finset (Finset ℕ))
      (T : Finset ℕ) (rows : Finset ℕ → Finset ℕ),
      0 < h → 0 < p → 2 ≤ U → 20 ≤ Real.log (U:ℝ) →
      Real.exp (4200*Real.log (U:ℝ)) ≤ G → h*G*N ≤ M →
      0 < η → reciprocalMass E ≤ η → (∀ q ∈ P, q.Prime ∧ U < q) →
      (∀ q ∈ E, q.Prime ∧ U < q) →
      (∀ D ∈ F, D ⊆ P ∧ D.card ≤ R ∧ p ∈ D ∧ (D.prod id)^2 ≤ N*p) →
      T ⊆ F.biUnion rows →
      (∀ D ∈ F, ∀ a ∈ rows D, a ∈ window 0 M ∧ (∀ q ∈ primesTo U, ¬q ∣ a/h) ∧
        ∃ e ∈ E, h*(D.prod id*e) ∣ a ∧ U*(h*(D.prod id*e)) ≤ M) →
      let banks := fun D : Finset ℕ => (window s M).filter
        (fun v => h*D.prod id ∣ v ∧ ∀ q ∈ primesTo U, ¬q ∣ v/h)
      1/(C*((2:ℝ)^R*Real.exp (reciprocalMass P))*η)*(T.card:ℝ) ≤ ((F.biUnion banks).card:ℝ) := by
  classical
  obtain ⟨C₁,c₁,mult⟩ := slow_rare_actual_multiplicity
  obtain ⟨C₂,c₂,moment⟩ := slow_anchor_actual_moments
  refine ⟨4*C₁*C₂,by positivity,?_⟩
  intro s M h U G N p R η P E F T rows hp pp hu ul reserve capacity ep em pr er fam cover assigned banks
  let V := ∏ q ∈ primesTo U, (1-1/(q:ℝ))
  let H := (M:ℝ)/h
  let μ := reciprocalMass P
  let S := H*V*∑ D ∈ F, 1/((D.prod id:ℕ):ℝ)
  let g := (2:ℝ)^R*Real.exp μ
  let b := η
  let K := C₂*g
  have vn : 0 ≤ V := by
    apply prod_nonneg
    intro q hq
    have r : (2:ℝ) ≤ q := by exact_mod_cast (mem_filter.mp hq).2.two_le
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  have mn : 0 ≤ μ := sum_nonneg fun _ _ => by positivity
  have sn : 0 ≤ S := mul_nonneg (mul_nonneg (by dsimp [H]; positivity) vn)
    (sum_nonneg fun _ _ => by positivity)
  have bn : 0 ≤ b := by dsimp [b]; positivity
  have kp : 0 < K := by dsimp [K,g]; positivity
  have each (D : Finset ℕ) (hd : D ∈ F) :
      ((rows D).card:ℝ) ≤ C₁*(H*V*(1/((D.prod id:ℕ):ℝ)))*b := by
    have dp : 0 < D.prod id := prod_pos fun q hq => (pr q ((fam D hd).1 hq)).1.pos
    have free (q : ℕ) (hq : q ∈ primesTo U) : ¬q ∣ D.prod id := by
      have qp := (mem_filter.mp hq).2
      have qu : q ≤ U := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hq).1)
      have aux (J : Finset ℕ) (js : J ⊆ D) : ¬q ∣ J.prod id := by
        induction J using Finset.induction_on with
        | empty => simpa using qp.not_dvd_one
        | @insert j J hj ih =>
          rw [prod_insert hj]
          intro dv
          rcases qp.dvd_mul.mp dv with dv|dv
          · have eq := (Nat.prime_dvd_prime_iff_eq qp (pr j ((fam D hd).1 (js (mem_insert_self _ _)))).1).mp dv
            have ju := (pr j ((fam D hd).1 (js (mem_insert_self _ _)))).2
            rw [← eq] at ju
            exact (not_lt_of_ge qu) ju
          · exact ih (fun x hx => js (mem_insert_of_mem hx)) dv
      exact aux D (fun _ hx => hx)
    have e := mult M U h (D.prod id) E (rows D) hu hp dp free er (assigned D hd)
    refine e.trans ((mul_le_mul_of_nonneg_left em (by positivity)).trans_eq ?_)
    dsimp [H,V,b]
    push_cast
    ring
  have tc : (T.card:ℝ) ≤ ∑ D ∈ F, ((rows D).card:ℝ) := by
    exact_mod_cast (card_le_card cover).trans (Finset.card_biUnion_le (s := F) (t := rows))
  have mass : (T.card:ℝ) ≤ C₁*S*b := by
    refine tc.trans ((sum_le_sum each).trans_eq ?_)
    simp only [S,mul_sum,sum_mul]
  have moments : S/2 ≤ ∑ D ∈ F, ((banks D).card:ℝ) ∧
      (∑ D ∈ F, ∑ E ∈ F, ((banks D ∩ banks E).card:ℝ)) ≤ K*S := by
    have e := moment s M h U G N p R P F hp pp hu ul reserve capacity pr fam
    simpa only [K,g,S,H,V,μ,banks,mul_assoc] using e
  by_cases sz : S = 0
  · have zero : (T.card:ℝ) = 0 := by
      rw [sz,mul_zero,zero_mul] at mass
      exact le_antisymm mass (Nat.cast_nonneg _)
    rw [zero,mul_zero]
    positivity
  · have spos : 0 < S := lt_of_le_of_ne sn (Ne.symm sz)
    have support := adaptive_family_support_bound F banks S (1/2) K
      spos (by norm_num) kp (by simpa only [div_eq_mul_inv,mul_comm,one_mul] using moments.1) moments.2
    refine le_trans ?_ support
    apply (le_div_iff₀ kp).mpr
    have gp : 0 < g := by dsimp [g]; positivity
    have eq : 1/(4*C₁*C₂*g*η)*(T.card:ℝ)*K = (T.card:ℝ)/(4*C₁*η) := by
      dsimp [K]
      field_simp [c₁.ne',c₂.ne',gp.ne',ep.ne'] <;> ring
    change 1/(4*C₁*C₂*g*η)*(T.card:ℝ)*K ≤ _
    rw [eq]
    apply (div_le_iff₀ (by positivity : 0 < 4*C₁*η)).mpr
    convert mass using 1 <;> dsimp [b] <;> ring


/-- §7: sum rare-omission families against the actual hinge, once per root. -/
theorem slow_rare_anchor_payment :
    ∃ C : ℝ, 0 < C ∧ ∀ (s M U G R : ℕ) (η σ θ : ℝ)
      (P E I : Finset ℕ) (F : Finset (ℕ×ℕ))
      (D : ℕ×ℕ → Finset (Finset ℕ)) (T : ℕ×ℕ → Finset ℕ)
      (rows : ℕ×ℕ → Finset ℕ → Finset ℕ) (N profile : ℕ → ℕ)
      (Q : ℕ → Finset ℕ) (z Z : ℕ → ℝ),
      2 ≤ U → 20 ≤ Real.log (U:ℝ) →
      Real.exp (4200*Real.log (U:ℝ)) ≤ G →
      0 < η → reciprocalMass E ≤ η → 0 < σ → 0 < θ →
      (∀ q ∈ P, q.Prime ∧ U < q) → (∀ q ∈ E, q.Prime ∧ U < q) →
      (∀ e ∈ F, 0 < e.1 ∧ 0 < e.2 ∧ e.1*G*N e.1 ≤ M ∧ θ ≤ z e.2) →
      (∀ e ∈ F, ∀ A ∈ D e, A ⊆ P ∧ A.card ≤ R ∧ e.2 ∈ A ∧
        (A.prod id)^2 ≤ N e.1*e.2) →
      (∀ e ∈ F, T e ⊆ (D e).biUnion (rows e)) →
      (∀ e ∈ F, ∀ A ∈ D e, ∀ a ∈ rows e A,
        a ∈ window 0 M ∧ (∀ q ∈ primesTo U, ¬q ∣ a/e.1) ∧
        ∃ f ∈ E, e.1*(A.prod id*f) ∣ a ∧ U*(e.1*(A.prod id*f)) ≤ M) →
      (∀ q, 0 ≤ z q) →
      (∀ v ∈ I, (Q v).sum z ≤ Z v) →
      (∀ e ∈ F, ∀ A ∈ D e, ∀ v ∈ window s M,
        e.1*A.prod id ∣ v → (∀ q ∈ primesTo U, ¬q ∣ v/e.1) →
        v ∈ I ∧ profile v = e.1 ∧ e.2 ∈ Q v ∧ 1+σ ≤ Z v) →
      (σ/(1+σ))*(1/(C*((2:ℝ)^R*Real.exp (reciprocalMass P))*η))*θ*(∑ e ∈ F, ((T e).card:ℝ)) ≤
        ∑ v ∈ I, max (Z v-1) 0 := by
  classical
  obtain ⟨C,cp,expand⟩ := slow_rare_anchor_expansion
  refine ⟨C,cp,?_⟩
  intro s M U G R η σ θ P E I F D T rows N profile Q z Z hu ul reserve ep em sp tp pr er
    roots fam cover assigned zn load bank
  let banks := fun (e : ℕ×ℕ) (A : Finset ℕ) => (window s M).filter
    (fun v => e.1*A.prod id ∣ v ∧ ∀ q ∈ primesTo U, ¬q ∣ v/e.1)
  let Cbank := fun e => (D e).biUnion (banks e)
  have expansion (e : ℕ×ℕ) (he : e ∈ F) :
      (1/(C*((2:ℝ)^R*Real.exp (reciprocalMass P))*η))*((T e).card:ℝ) ≤ ((Cbank e).card:ℝ) :=
    expand s M e.1 U G (N e.1) e.2 R η P E (D e) (T e) (rows e)
      (roots e he).1 (roots e he).2.1 hu ul reserve (roots e he).2.2.1
      ep em pr er (fam e he) (cover e he) (assigned e he)
  have info (e : ℕ×ℕ) (he : e ∈ F) (v : ℕ) (hv : v ∈ Cbank e) :
      v ∈ I ∧ profile v = e.1 ∧ e.2 ∈ Q v ∧ 1+σ ≤ Z v := by
    obtain ⟨A,hA,hv⟩ := mem_biUnion.mp hv
    obtain ⟨hw,hd,hq⟩ := mem_filter.mp hv
    exact bank e he A hA v hw hd hq
  have paid := anchor_rooted_family_payment F I Cbank T profile Q z Z σ (1/(C*((2:ℝ)^R*Real.exp (reciprocalMass P))*η))
    sp (by positivity) zn (fun e he v hv => (info e he v hv).1)
    (fun e he v hv => (info e he v hv).2) load expansion
  have w : θ*(∑ e ∈ F, ((T e).card:ℝ)) ≤
      ∑ e ∈ F, z e.2*((T e).card:ℝ) := by
    rw [mul_sum]
    exact sum_le_sum fun e he => mul_le_mul_of_nonneg_right (roots e he).2.2.2 (Nat.cast_nonneg _)
  calc
    _ = (σ/(1+σ)*(1/(C*((2:ℝ)^R*Real.exp (reciprocalMass P))*η)))*(θ*(∑ e ∈ F, ((T e).card:ℝ))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left w (by positivity)).trans paid

end
end Erdos708
