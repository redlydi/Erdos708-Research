import Erdos708.RobustComparison

namespace Erdos708
open Finset
noncomputable section

private def projectionCut (f : Finset ℕ → ℝ) (r : ℕ) (B : Finset ℕ) : ℝ :=
  ∑ D∈B.powerset, if D.card≤r then maskDelta f D else 0

private theorem projection_delta_insert (f : Finset ℕ → ℝ) (p : ℕ) (D : Finset ℕ)
    (hp : p∉D) :
    maskDelta f (insert p D)=maskDelta (fun E=>f (insert p E)-f E) D := by
  unfold maskDelta
  rw [sum_powerset_insert hp]
  have e : (∑ E∈D.powerset,(-1:ℝ)^((insert p D).card-E.card)*f E)=
      -(∑ E∈D.powerset,(-1:ℝ)^(D.card-E.card)*f E) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro E he
    have le := card_le_card (mem_powerset.mp he)
    rw [card_insert_of_not_mem hp,show D.card+1-E.card=D.card-E.card+1 by omega,pow_succ]
    ring
  have ee : (∑ E∈D.powerset,(-1:ℝ)^((insert p D).card-(insert p E).card)*f (insert p E))=
      ∑ E∈D.powerset,(-1:ℝ)^(D.card-E.card)*f (insert p E) := by
    apply sum_congr rfl
    intro E he
    have h : p∉E := fun h=>hp (mem_powerset.mp he h)
    rw [card_insert_of_not_mem hp,card_insert_of_not_mem h,Nat.add_sub_add_right]
  rw [e,ee]
  simp only [mul_sub,sum_sub_distrib]
  ring

private theorem projection_step (f : Finset ℕ → ℝ) (r p : ℕ) (B : Finset ℕ)
    (hp : p∉B) :
    projectionCut f (r+1) (insert p B)=projectionCut f (r+1) B+
      projectionCut (fun E=>f (insert p E)-f E) r B := by
  unfold projectionCut
  rw [sum_powerset_insert hp]
  congr 1
  apply sum_congr rfl
  intro E he
  have pe : p∉E := fun e=>hp (mem_powerset.mp he e)
  rw [card_insert_of_not_mem pe,projection_delta_insert f p E pe]
  by_cases h : E.card≤r
  · simp [h,show E.card+1≤r+1 by omega]
  · simp [h,show ¬E.card+1≤r+1 by omega]

private theorem projection_exact (f : Finset ℕ → ℝ) (r : ℕ) (B : Finset ℕ)
    (hr : B.card≤r) : projectionCut f r B=f B := by
  unfold projectionCut
  rw [← mask_interpolation f B]
  exact sum_congr rfl fun E he=>if_pos ((card_le_card (mem_powerset.mp he)).trans hr)

private theorem projection_zero (f : Finset ℕ → ℝ) (B : Finset ℕ) :
    projectionCut f 0 B=f ∅ := by
  unfold projectionCut
  rw [sum_eq_single ∅]
  · simp [maskDelta]
  · intro E _ ne
    have h : ¬E.card≤0 := by
      intro h
      exact ne (card_eq_zero.mp (by omega))
    exact if_neg h
  · intro h
    exact (h (mem_powerset.mpr (empty_subset B))).elim

private theorem sign_choice (n : ℕ) : (-1:ℝ)^n=1 ∨ (-1:ℝ)^n= -1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    rcases ih with h|h <;> rw [h] <;> norm_num

/-- An alternating-signed face function has nonpositive truncated
Möbius sum above the cutoff. This inductive sign argument replaces the
explicit alternating binomial kernel without changing the projection. -/
private theorem projection_sign (B : Finset ℕ) (r : ℕ) (f : Finset ℕ → ℝ)
    (hr : r≤B.card)
    (sgn : ∀ E⊆B,E.card≤r → (-1:ℝ)^(r-E.card)*f E≤0) :
    projectionCut f r B≤0 := by
  induction B using Finset.induction_on generalizing r f with
  | empty =>
    have eq : r=0 := by simpa using hr
    subst r
    rw [projection_zero]
    simpa using sgn ∅ (empty_subset _) (by simp)
  | @insert p B hp ih =>
    by_cases eq : r=(insert p B).card
    · rw [projection_exact f r _ eq.ge]
      simpa [eq] using sgn (insert p B) (subset_refl _) eq.ge
    · have rb : r≤B.card := by
        rw [card_insert_of_not_mem hp] at hr eq
        omega
      cases r with
      | zero =>
        rw [projection_zero]
        simpa using sgn ∅ (empty_subset _) (by simp)
      | succ r =>
        rw [projection_step f r p B hp]
        apply add_nonpos
        · exact ih (r+1) f rb (fun E he h=>sgn E (he.trans (subset_insert _ _)) h)
        · apply ih r (fun E=>f (insert p E)-f E) (by omega)
          intro E he hc
          have pe : p∉E := fun h=>hp (he h)
          have ins : insert p E⊆insert p B := insert_subset_insert p he
          have ic : (insert p E).card≤r+1 := by rw [card_insert_of_not_mem pe]; omega
          have a := sgn (insert p E) ins ic
          have b := sgn E (he.trans (subset_insert _ _)) (by omega)
          rw [card_insert_of_not_mem pe,Nat.add_sub_add_right] at a
          rw [show r+1-E.card=r-E.card+1 by omega,pow_succ] at b
          rw [mul_sub]
          linarith only [a,b]

/-- Source Theorem 1, §§2–3 of the projection report: the same parity
assignment as (6) supplies a single upper certificate on every mask,
for arbitrary monotone slack functions satisfying (4). -/
theorem uniform_projection_certificate (P : Finset ℕ) (r : ℕ)
    (l u : Finset ℕ → ℝ)
    (bounds : ∀ B⊆P,0≤l B ∧ l B≤u B)
    (mono : ∀ A⊆P,∀ B⊆P,A⊆B → u A≤u B)
    (del : ∀ B⊆P,∀ i∈P,i∉B → l (insert i B)≤u B) :
    ∃ a : Finset ℕ → ℝ,
      (∀ D,¬(D⊆P ∧ D.card≤r) → a D=0) ∧
      (∀ B⊆P,booleanValue a B≤u B) ∧
      (∀ B⊆P,B.card≤r → l B≤booleanValue a B) := by
  classical
  let g := fun D : Finset ℕ=>if (-1:ℝ)^(r-D.card)=1 then l D else u D
  let a := fun D : Finset ℕ=>if D⊆P ∧ D.card≤r then maskDelta g D else 0
  have eval (B : Finset ℕ) (hb : B⊆P) : booleanValue a B=projectionCut g r B := by
    unfold booleanValue projectionCut
    exact sum_congr rfl fun D hd=>by simp [a,(mem_powerset.mp hd).trans hb]
  have sandwich (B : Finset ℕ) (hb : B⊆P) : l B≤g B ∧ g B≤u B := by
    unfold g
    split
    · exact ⟨le_rfl,(bounds B hb).2⟩
    · exact ⟨(bounds B hb).2,le_rfl⟩
  have upper (B : Finset ℕ) (hb : B⊆P) : projectionCut g r B≤u B := by
    induction B using Finset.induction_on with
    | empty =>
      rw [projection_exact g r ∅ (by simp)]
      exact (sandwich ∅ (empty_subset P)).2
    | @insert p B hp ih =>
      have bs : B⊆P := (subset_insert _ _).trans hb
      by_cases feasible : (insert p B).card≤r
      · rw [projection_exact g r _ feasible]
        exact (sandwich _ hb).2
      · have rb : r≤B.card := by rw [card_insert_of_not_mem hp] at feasible; omega
        have m := mono B bs (insert p B) hb (subset_insert _ _)
        cases r with
        | zero =>
          rw [projection_zero]
          exact (sandwich ∅ (empty_subset P)).2.trans
            (mono ∅ (empty_subset P) _ hb (empty_subset _))
        | succ k =>
          rw [projection_step g k p B hp]
          have h : projectionCut (fun E=>g (insert p E)-g E) k B≤0 := by
            apply projection_sign B k _ (by omega)
            intro E he hc
            have pe : p∉E := fun h=>hp (he h)
            have es : E⊆P := he.trans bs
            have ins : insert p E⊆P := (insert_subset_insert p he).trans hb
            have gp : p∈P := hb (mem_insert_self _ _)
            have ge : (insert p E).card=E.card+1 := card_insert_of_not_mem pe
            have sg := sign_choice (k-E.card)
            rcases sg with s|s
            · have t : (-1:ℝ)^(k+1-E.card)= -1 := by
                rw [show k+1-E.card=k-E.card+1 by omega,pow_succ,s]; norm_num
              simp only [g,ge,Nat.add_sub_add_right,s,t,if_true,show (-1:ℝ)≠1 by norm_num,if_false,one_mul]
              exact sub_nonpos.mpr (del E es p gp pe)
            · have t : (-1:ℝ)^(k+1-E.card)=1 := by
                rw [show k+1-E.card=k-E.card+1 by omega,pow_succ,s]; norm_num
              simp only [g,ge,Nat.add_sub_add_right,s,t,if_true,show (-1:ℝ)≠1 by norm_num,if_false]
              have le := (bounds E es).2.trans (mono E es (insert p E) ins (subset_insert _ _))
              linarith
          linarith only [ih bs,m,h]
  refine ⟨a,fun D h=>if_neg h,fun B hb=>?_,fun B hb hr=>?_⟩
  · rw [eval B hb]
    exact upper B hb
  · rw [eval B hb,projection_exact g r B hr]
    exact (sandwich B hb).1

/-- Free-block extension (8). The polynomial is obtained by inserting
one free-coordinate selector at a time. The rank bound concerns only
non-free coordinates, and all coefficients outside the complex vanish. -/
theorem free_block_projection_certificate (C P : Finset ℕ) (r : ℕ)
    (cp : C⊆P) (l u : Finset ℕ → ℝ)
    (bounds : ∀ B⊆P,0≤l B ∧ l B≤u B)
    (mono : ∀ A⊆P,∀ B⊆P,A⊆B → u A≤u B)
    (del : ∀ B⊆P,∀ i∈P,i∉B → l (insert i B)≤u B) :
    ∃ a : Finset ℕ → ℝ,
      (∀ D,¬(D⊆P ∧ (D\C).card≤r) → a D=0) ∧
      (∀ B⊆P,booleanValue a B≤u B) ∧
      (∀ B⊆P,(B\C).card≤r → l B≤booleanValue a B) := by
  classical
  induction C using Finset.induction_on generalizing P l u with
  | empty =>
    simpa only [sdiff_empty] using uniform_projection_certificate P r l u bounds mono del
  | @insert p C hp ih =>
    let Q := P.erase p
    have pp : p∈P := cp (mem_insert_self _ _)
    have cq : C⊆Q := by
      intro i hi
      exact mem_erase.mpr ⟨fun eq=>hp (eq ▸ hi),cp (mem_insert_of_mem hi)⟩
    have qs : Q⊆P := erase_subset _ _
    have ins (B : Finset ℕ) (hb : B⊆Q) : insert p B⊆P :=
      insert_subset pp (hb.trans qs)
    obtain ⟨a₀,s₀,u₀,l₀⟩ := ih Q cq l u
      (fun B hb=>bounds B (hb.trans qs))
      (fun A ha B hb h=>mono A (ha.trans qs) B (hb.trans qs) h)
      (fun B hb i hi ni=>del B (hb.trans qs) i (qs hi) ni)
    obtain ⟨a₁,s₁,u₁,l₁⟩ := ih Q cq (fun B=>l (insert p B)) (fun B=>u (insert p B))
      (fun B hb=>bounds _ (ins B hb))
      (fun A ha B hb h=>mono _ (ins A ha) _ (ins B hb) (insert_subset_insert p h))
      (fun B hb i hi ni=>by
        have ip : i≠p := (mem_erase.mp hi).1
        have ni' : i∉insert p B := by simp [ip,ni]
        simpa only [insert_comm] using del (insert p B) (ins B hb) i (qs hi) ni')
    let a := fun D : Finset ℕ=>if p∈D then a₁ (D.erase p)-a₀ (D.erase p) else a₀ D
    have eqrank (B : Finset ℕ) : B\insert p C=(B.erase p)\C := by
      ext i
      simp only [mem_sdiff,mem_insert,mem_erase]
      tauto
    have support (D : Finset ℕ) (hd : ¬(D⊆P ∧ (D\insert p C).card≤r)) : a D=0 := by
      by_cases pe : p∈D
      · have no : ¬(D.erase p⊆Q ∧ ((D.erase p)\C).card≤r) := by
          rintro ⟨sub,rank⟩
          apply hd
          rw [eqrank]
          exact ⟨by rw [← insert_erase pe]; exact ins _ sub,rank⟩
        simp [a,pe,s₀ _ no,s₁ _ no]
      · have no : ¬(D⊆Q ∧ (D\C).card≤r) := by
          rintro ⟨sub,rank⟩
          apply hd
          rw [eqrank,erase_eq_of_not_mem pe]
          exact ⟨sub.trans qs,rank⟩
        simp [a,pe,s₀ _ no]
    have eval₀ (B : Finset ℕ) (pn : p∉B) : booleanValue a B=booleanValue a₀ B := by
      unfold booleanValue
      apply sum_congr rfl
      intro D hd
      have pd : p ∉ D := fun h => pn (mem_powerset.mp hd h)
      exact if_neg pd
    have eval₁ (B : Finset ℕ) (pn : p∉B) : booleanValue a (insert p B)=booleanValue a₁ B := by
      unfold booleanValue
      rw [sum_powerset_insert pn]
      have eq₀ : (∑ D∈B.powerset,a D)=∑ D∈B.powerset,a₀ D :=
        eval₀ B pn
      have eq₁ : (∑ D∈B.powerset,a (insert p D))=∑ D∈B.powerset,(a₁ D-a₀ D) := by
        apply sum_congr rfl
        intro D hd
        have pd : p∉D := fun h=>pn (mem_powerset.mp hd h)
        simp [a,pd]
      rw [eq₀,eq₁,sum_sub_distrib]
      ring
    refine ⟨a,support,?_,?_⟩
    · intro B hb
      by_cases pe : p∈B
      · have bs : B.erase p⊆Q := by
          intro i hi
          exact mem_erase.mpr ⟨(mem_erase.mp hi).1,hb (mem_erase.mp hi).2⟩
        have e := u₁ (B.erase p) bs
        rw [insert_erase pe] at e
        have ev : booleanValue a B=booleanValue a₁ (B.erase p) := by
          conv_lhs => rw [← insert_erase pe]
          exact eval₁ _ (not_mem_erase _ _)
        rw [ev]
        exact e
      · rw [eval₀ B pe]
        exact u₀ B (fun i hi=>mem_erase.mpr ⟨fun eq=>pe (eq ▸ hi),hb hi⟩)
    · intro B hb hr
      rw [eqrank] at hr
      by_cases pe : p∈B
      · have bs : B.erase p⊆Q := by
          intro i hi
          exact mem_erase.mpr ⟨(mem_erase.mp hi).1,hb (mem_erase.mp hi).2⟩
        have e := l₁ (B.erase p) bs hr
        rw [insert_erase pe] at e
        have ev : booleanValue a B=booleanValue a₁ (B.erase p) := by
          conv_lhs => rw [← insert_erase pe]
          exact eval₁ _ (not_mem_erase _ _)
        rw [ev]
        exact e
      · rw [erase_eq_of_not_mem pe] at hr
        rw [eval₀ B pe]
        exact l₀ B (fun i hi=>mem_erase.mpr ⟨fun eq=>pe (eq ▸ hi),hb hi⟩) hr

/-- Good links of the original marginal lifting construction need not
supply assumed local polynomials: uniform or free-block geometry produces
them for the actual pair of hinge increments, with the vanishing case
also included. These are exactly the local hypotheses of the checked
global lifting theorem. -/
theorem structured_good_link_certificates (P : Finset ℕ) (K : Finset (Finset ℕ))
    (good : Finset ℕ) (C F : ℕ → Finset ℕ) (r : ℕ → ℕ)
    (w : ℕ → ℝ) (d : ℝ) (wp : ∀ i∈P,0≤w i ∧ w i≤1)
    (gp : good⊆P) (cp : ∀ q∈good,C q⊆P) (fp : ∀ q∈good,F q⊆C q)
    (geom : ∀ q∈good,
      (∀ D⊆C q,insert q D∈K ↔ (D\F q).card≤r q) ∨
      (∀ D⊆C q,insert q D∈K → marginalInc (d+1) (D.sum w) (w q)=0)) :
    ∃ a : ℕ → Finset ℕ → ℝ,
      (∀ q∈good,∀ D,¬(D⊆C q ∧ insert q D∈K) → a q D=0) ∧
      (∀ q∈good,∀ B⊆C q,booleanValue (a q) B≤marginalInc d (B.sum w) (w q)) ∧
      (∀ q∈good,∀ B⊆C q,insert q B∈K →
        marginalInc (d+1) (B.sum w) (w q)≤booleanValue (a q) B) := by
  classical
  have locCert (q : ℕ) (hq : q∈good) :
      ∃ a : Finset ℕ → ℝ,
        (∀ D,¬(D⊆C q ∧ insert q D∈K) → a D=0) ∧
        (∀ B⊆C q,booleanValue a B≤marginalInc d (B.sum w) (w q)) ∧
        (∀ B⊆C q,insert q B∈K → marginalInc (d+1) (B.sum w) (w q)≤booleanValue a B) := by
    have z := (wp q (gp hq)).1
    have mn (a b e : ℝ) (ab : a≤b) : marginalInc e a (w q)≤marginalInc e b (w q) := by
      unfold marginalInc
      simp only [max_def]
      split_ifs <;> linarith
    have non (a e : ℝ) : 0≤marginalInc e a (w q) := by
      unfold marginalInc
      simp only [max_def]
      split_ifs <;> linarith
    have shift (a e : ℝ) : marginalInc (e+1) a (w q)=marginalInc e (a-1) (w q) := by
      unfold marginalInc
      congr 1 <;> congr 1 <;> ring
    rcases geom q hq with shape|zero
    · let l := fun B : Finset ℕ=>marginalInc (d+1) (B.sum w) (w q)
      let u := fun B : Finset ℕ=>marginalInc d (B.sum w) (w q)
      have bounds (B : Finset ℕ) (hb : B⊆C q) : 0≤l B ∧ l B≤u B := by
        refine ⟨non _ _,?_⟩
        dsimp [l,u]
        rw [shift]
        exact mn _ _ _ (by linarith)
      have mono (A : Finset ℕ) (ha : A⊆C q) (B : Finset ℕ) (hb : B⊆C q) (ab : A⊆B) : u A≤u B :=
        mn _ _ _ (sum_le_sum_of_subset_of_nonneg ab (fun i hi _=>(wp i (cp q hq (hb hi))).1))
      have del (B : Finset ℕ) (hb : B⊆C q) (i : ℕ) (hi : i∈C q) (ni : i∉B) :
          l (insert i B)≤u B := by
        dsimp [l,u]
        rw [shift,sum_insert ni]
        exact mn _ _ _ (by linarith [(wp i (cp q hq hi)).2])
      obtain ⟨a,s,up,lo⟩ := free_block_projection_certificate (F q) (C q) (r q)
        (fp q hq) l u bounds mono del
      exact ⟨a,fun D h=>s D (fun e=>h ⟨e.1,(shape D e.1).mpr e.2⟩),up,
        fun B hb hf=>lo B hb ((shape B hb).mp hf)⟩
    · refine ⟨fun _=>0,fun _ _=>rfl,?_,?_⟩
      · intro B hb
        simpa [booleanValue] using non (B.sum w) d
      · intro B hb hf
        simp [booleanValue,zero B hb hf]
  have all (q : ℕ) : ∃ a : Finset ℕ → ℝ, q∈good →
      (∀ D,¬(D⊆C q ∧ insert q D∈K) → a D=0) ∧
      (∀ B⊆C q,booleanValue a B≤marginalInc d (B.sum w) (w q)) ∧
      (∀ B⊆C q,insert q B∈K → marginalInc (d+1) (B.sum w) (w q)≤booleanValue a B) := by
    by_cases h : q∈good
    · obtain ⟨a,ha⟩ := locCert q h
      exact ⟨a,fun _=>ha⟩
    · exact ⟨fun _=>0,fun e=>(h e).elim⟩
  choose a ha using all
  exact ⟨a,fun q h=>(ha q h).1,fun q h=>(ha q h).2.1,fun q h=>(ha q h).2.2⟩


/-- The source marginal-lift inequality with all structured predecessor
certificates constructed from their geometry, rather than assumed. -/
theorem structured_marginal_lift_robust (P : Finset ℕ) (K : Finset (Finset ℕ))
    (good : Finset ℕ) (C F : ℕ → Finset ℕ) (r : ℕ → ℕ)
    (w : ℕ → ℝ) (d : ℝ) (dp : 0≤d)
    (wp : ∀ i∈P,0≤w i ∧ w i≤1)
    (kg : K⊆P.powerset) (down : ∀ B∈K,∀ D⊆B,D∈K)
    (gp : good⊆P) (cp : ∀ q∈good,C q⊆P) (fp : ∀ q∈good,F q⊆C q)
    (pred : ∀ q∈good,∀ i∈C q,i<q)
    (link : ∀ B∈K,∀ q∈B,q∈good → B.filter (·<q)⊆C q)
    (geom : ∀ q∈good,
      (∀ D⊆C q,insert q D∈K ↔ (D\F q).card≤r q) ∨
      (∀ D⊆C q,insert q D∈K → marginalInc (d+1) (D.sum w) (w q)=0))
    (μ ν : Finset ℕ → ℝ) (mp : ∀ B∈K,0≤μ B)
    (np : ∀ B∈P.powerset,0≤ν B) :
    let J := K.filter Finset.Nonempty
    let loss := fun B : Finset ℕ => ∑ q∈B\good,
      marginalInc (d+1) ((B.filter (·<q)).sum w) (w q)
    let moment := fun (R : Finset (Finset ℕ)) (m : Finset ℕ → ℝ) D =>
      ∑ B∈R,m B*(if D⊆B then 1 else 0)
    (∑ B∈K,μ B*max (B.sum w-d-1) 0) - ∑ B∈K,μ B*loss B ≤
      (∑ B∈P.powerset,ν B*max (B.sum w-d) 0) +
      ∑ D∈J,(3:ℝ)^D.card*|moment K μ D-moment P.powerset ν D| := by
  obtain ⟨a,s,up,lo⟩ := structured_good_link_certificates P K good C F r w d wp gp cp fp geom
  exact marginal_lift_robust P K good C w d dp wp kg down pred link a s up lo μ ν mp np

end
end Erdos708
