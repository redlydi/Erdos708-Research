import Erdos708.AnchorPaymentCompletion
import Erdos708.ValuationMoments
import Erdos708.FiniteCompensation

namespace Erdos708
open Finset
noncomputable section

theorem interval_simultaneous_progressions (J : Finset ℕ) (d N : ℕ → ℕ)
    (dp : ∀ j ∈ J, 0 < d j) (s M : ℕ)
    (budget : (∑ j ∈ J, d j*N j) ≤ M) :
    ∃ F : ℕ → Finset ℕ,
      (∀ j ∈ J, F j ⊆ window s M ∧ (F j).card = N j ∧
        ∀ b ∈ F j, d j ∣ b) ∧
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (F i) (F j)) := by
  classical
  induction J using Finset.induction_on generalizing s M with
  | empty => exact ⟨fun _ => ∅,by simp,by simp⟩
  | @insert i J ni ih =>
    let L := d i*N i
    have li : L ≤ M := by
      rw [sum_insert ni] at budget
      dsimp [L]
      omega
    have tail : (∑ j ∈ J, d j*N j) ≤ M-L := by
      rw [sum_insert ni] at budget
      dsimp [L]
      omega
    obtain ⟨G,gb,gd⟩ := ih (fun j hj => dp j (mem_insert_of_mem hj)) (s+L) (M-L) tail
    have cap := interval_multiple_capacity s L (d i) (N i) (dp i (mem_insert_self _ _))
      (by dsimp [L]; exact (Nat.mul_comm _ _).le)
    change N i ≤ ((window s L).filter (d i ∣ ·)).card at cap
    obtain ⟨T,ts,tc⟩ := exists_subset_card_eq cap
    have tm : T ⊆ window s L := ts.trans (filter_subset _ _)
    have sep (j : ℕ) (hj : j ∈ J) : Disjoint T (G j) := by
      apply disjoint_left.mpr
      intro b bt bg
      have l := (mem_Ioc.mp (tm bt)).2
      have r := (mem_Ioc.mp ((gb j hj).1 bg)).1
      omega
    refine ⟨fun j => if j=i then T else G j,?_,?_⟩
    · intro j hj
      by_cases e : j=i
      · subst j
        simp only [if_pos rfl]
        refine ⟨?_,tc,fun b hb => (mem_filter.mp (ts hb)).2⟩
        intro b hb
        obtain ⟨lo,up⟩ := mem_Ioc.mp (tm hb)
        exact mem_Ioc.mpr ⟨lo,by omega⟩
      · simp only [if_neg e]
        have hJ := (mem_insert.mp hj).resolve_left e
        refine ⟨?_,(gb j hJ).2⟩
        intro b hb
        obtain ⟨lo,up⟩ := mem_Ioc.mp ((gb j hJ).1 hb)
        exact mem_Ioc.mpr ⟨by omega,by omega⟩
    · intro j hj k hk ne
      by_cases e : j=i <;> by_cases f : k=i
      · exact False.elim (ne (e.trans f.symm))
      · subst j
        simpa [f] using sep k ((mem_insert.mp hk).resolve_left f)
      · subst k
        simpa [e] using (sep j ((mem_insert.mp hj).resolve_left e)).symm
      · simpa [e,f] using gd j ((mem_insert.mp hj).resolve_left e) k ((mem_insert.mp hk).resolve_left f) ne

theorem interval_source_level_budget (J : Finset ℕ) (s l : ℕ → ℕ) (q : ℕ)
    (qp : 0 < q) :
    (∑ j ∈ J, countLevel (window (s j) (l j)) q) ≤
      (∑ j ∈ J, l j)/q + (J.filter (fun j => q ≤ s j+l j)).card := by
  classical
  have point (j : ℕ) (hj : j ∈ J) :
      countLevel (window (s j) (l j)) q ≤ l j/q + if q ≤ s j+l j then 1 else 0 := by
    by_cases h : q ≤ s j+l j
    · simpa [h] using (countLevel_window_error (s j) (l j) q qp).2
    · rw [if_neg h,countLevel_window _ _ _ qp]
      have e := Nat.div_eq_of_lt (lt_of_not_ge h)
      rw [e]
      simp
  have bound : (∑ j ∈ J, countLevel (window (s j) (l j)) q) ≤
      (∑ j ∈ J, l j/q) + (J.filter (fun j => q ≤ s j+l j)).card := by
    calc
      _ ≤ ∑ j ∈ J, (l j/q + if q ≤ s j+l j then 1 else 0) := sum_le_sum point
      _ = _ := by rw [sum_add_distrib,← sum_filter]; simp
  have floor : (∑ j ∈ J, l j/q) ≤ (∑ j ∈ J, l j)/q := by
    apply (Nat.le_div_iff_mul_le qp).mpr
    rw [sum_mul]
    exact sum_le_sum fun j _ => Nat.div_mul_le_self (l j) q
  exact bound.trans (Nat.add_le_add_right floor _)

theorem interval_large_profile_witness (s M d : ℕ) (h : M < d) :
    countLevel (window s M) d ≤ 1 := by
  have p : 0 < d := by omega
  have e := (countLevel_window_error s M d p).2
  simpa [Nat.div_eq_of_lt h] using e

theorem synthesis_compensation_bound {ι : Type*} [DecidableEq ι]
    (A J I : Finset ι) (X V : ι → ℝ) (c R E : ℝ)
    (sub : A ⊆ J) (vp : ∀ b ∈ I, 0 ≤ V b)
    (capacity : J.sum V ≤ I.sum V)
    (reserve : (∑ b ∈ J, max (X b-2) 0)+c*R-E ≤
      ∑ b ∈ I, max (X b-1) 0) :
    (∑ a ∈ A, (X a+V a))-(∑ b ∈ I, max (X b+V b-1) 0) ≤
      2*(A.card:ℝ)-
        ((∑ a ∈ A, max (2-X a) 0)+(∑ a ∈ J \ A, max (X a-2) 0))-c*R+
      (∑ b ∈ I, min (V b) (max (1-X b) 0))-(J \ A).sum V+E := by
  classical
  have point (b : ι) (hb : b ∈ I) :
      max (X b+V b-1) 0 =
        max (X b-1) 0+V b-min (V b) (max (1-X b) 0) := by
    have h := vp b hb
    simp only [min_def,max_def]
    split_ifs <;> linarith
  have target := sum_congr rfl point
  simp only [sum_sub_distrib,sum_add_distrib] at target
  have source (a : ι) (_ : a ∈ A) : X a =
      2+max (X a-2) 0-max (2-X a) 0 := by
    simp only [max_def]
    split_ifs <;> linarith
  have src := sum_congr rfl source
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at src
  have a := sum_sdiff (f := fun b => max (X b-2) 0) sub
  have v := sum_sdiff (f := V) sub
  rw [sum_add_distrib]
  linarith only [target,src,a,v,reserve,capacity]

theorem synthesis_cheap_price_deletion {ι : Type*}
    (A I : Finset ι) (X V r : ι → ℝ) (t : ℝ)
    (vp : ∀ b ∈ I, 0 ≤ V b)
    (small : ∀ a ∈ A, V a ≤ t*r a) :
    (∑ a ∈ A, (X a+V a))-(∑ b ∈ I, max (X b+V b-1) 0) ≤
    A.sum X-(∑ b ∈ I, max (X b-1) 0)+t*A.sum r := by
  have h := sum_le_sum small
  rw [← mul_sum] at h
  have g : (∑ b ∈ I, max (X b-1) 0) ≤ ∑ b ∈ I, max (X b+V b-1) 0 := by
    exact sum_le_sum fun b hb => max_le_max (by linarith [vp b hb]) le_rfl
  rw [sum_add_distrib]
  linarith only [h,g]

theorem prefix_concentrated_prime_demand (U : Finset ℕ) (q n : ℕ)
    (qp : q.Prime) (sub : U ⊆ window 0 (q*n)) :
    (∑ b ∈ U, (b.factorization q : ℝ)) ≤
      U.card+(n:ℝ)/((q:ℝ)-1) := by
  classical
  let K := max 1 (U.sup (fun b => b.factorization q))
  have k : 1 ≤ K := le_max_left _ _
  have eq : Icc 1 K = insert 1 (Icc 2 K) := by ext j; simp; omega
  have expansion :
      (∑ b ∈ U, (b.factorization q : ℝ)) =
        ∑ j ∈ Icc 1 K, (countLevel U (q^j):ℝ) := by
    calc
      _ = ∑ b ∈ U, ∑ j ∈ Icc 1 K, if q^j ∣ b then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro b hb
        exact valuation_layer_sum b q K (mem_Ioc.mp (sub hb)).1.ne' qp
          ((le_sup (f := fun b : ℕ => b.factorization q) hb).trans (le_max_right _ _))
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro j hj
        rw [← sum_filter]
        simp [countLevel]
  
  rw [expansion,eq,sum_insert (by simp),pow_one]
  have first : (countLevel U q:ℝ) ≤ U.card := by
    exact_mod_cast card_filter_le U (q ∣ ·)
  have tail : (∑ j ∈ Icc 2 K, (countLevel U (q^j):ℝ)) ≤
      (n:ℝ)/((q:ℝ)-1) := by
    have point (j : ℕ) (hj : j ∈ Icc 2 K) :
        (countLevel U (q^j):ℝ) ≤ (n:ℝ)/((q:ℝ)^(j-1)) := by
      have jpos := (mem_Icc.mp hj).1
      have qp0 : 0 < q^j := pow_pos qp.pos _
      have cc := card_le_card (filter_subset_filter (q^j ∣ ·) sub)
      change countLevel U (q^j) ≤ countLevel (window 0 (q*n)) (q^j) at cc
      rw [countLevel_window _ _ _ qp0,Nat.zero_add,Nat.zero_div,Nat.sub_zero] at cc
      have mul := (Nat.mul_le_mul_right (q^j) cc).trans (Nat.div_mul_le_self (q*n) (q^j))
      have rr : (countLevel U (q^j):ℝ)*(q:ℝ)^j ≤ (q:ℝ)*n := by exact_mod_cast mul
      have qR : 0 < (q:ℝ) := by exact_mod_cast qp.pos
      have ep : (q:ℝ)^j = (q:ℝ)^(j-1)*(q:ℝ) := by
        conv_lhs => rw [show j=(j-1)+1 by omega,pow_succ]
      rw [ep,← mul_assoc,mul_comm (q:ℝ) (n:ℝ)] at rr
      apply (le_div_iff₀ (pow_pos qR _)).mpr
      exact (mul_le_mul_right qR).mp rr
    have h := sum_le_sum point
    refine h.trans ?_
    have shift : (∑ j ∈ Icc 2 K, 1/(q:ℝ)^(j-1)) =
        ∑ j ∈ Icc 1 (K-1), 1/(q:ℝ)^j := by
      apply sum_bij (fun j _ => j-1)
      · intro j hj
        have h := mem_Icc.mp hj
        exact mem_Icc.mpr ⟨by omega,by omega⟩
      · intro j hj l hl e
        have a := (mem_Icc.mp hj).1
        have b := (mem_Icc.mp hl).1
        omega
      · intro j hj
        have h := mem_Icc.mp hj
        exact ⟨j+1,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
      · intros
        rfl
    simp only [div_eq_mul_inv,← mul_sum,one_mul] at shift h ⊢
    rw [shift]
    simpa only [one_div] using mul_le_mul_of_nonneg_left (reciprocal_layers_le q (K-1) qp) (Nat.cast_nonneg (α := ℝ) n)
  linarith only [first,tail]

theorem atom_exact_exclusion_cost (s H : ℕ) (R Q : Finset ℕ)
    (rp : R ⊆ window s H) (pos : ∀ q ∈ Q, 0 < q) :
    ((R.card:ℝ)-((R.filter (fun b => ∀ q ∈ Q, ¬ q ∣ b)).card:ℝ)) ≤
      (H:ℝ)*(∑ q ∈ Q, 1/(q:ℝ))+Q.card := by
  classical
  let B := R.filter (fun b => ∃ q ∈ Q, q ∣ b)
  have split : (R.filter (fun b => ∀ q ∈ Q, ¬ q ∣ b)).card+B.card = R.card := by
    have e := filter_card_add_filter_neg_card_eq_card (s := R) (p := fun b => ∃ q ∈ Q, q ∣ b)
    simpa [B,not_exists,not_and,add_comm] using e
  have eq : B = Q.biUnion (fun q => R.filter (q ∣ ·)) := by
    ext b
    simp only [B,mem_filter,mem_biUnion]
    tauto
  have count := card_biUnion_le (s := Q) (t := fun q => R.filter (q ∣ ·))
  rw [← eq] at count
  have realcount : (B.card:ℝ) ≤ ∑ q ∈ Q, ((R.filter (q ∣ ·)).card:ℝ) := by exact_mod_cast count
  have each (q : ℕ) (hq : q ∈ Q) : ((R.filter (q ∣ ·)).card:ℝ) ≤ (H:ℝ)/q+1 := by
    have e := (card_le_card (filter_subset_filter (q ∣ ·) rp)).trans (countLevel_window_error s H q (pos q hq)).2
    have q0 : 0 < (q:ℝ) := by exact_mod_cast pos q hq
    have f : ((H/q:ℕ):ℝ) ≤ (H:ℝ)/q :=
      (le_div_iff₀ q0).mpr (by exact_mod_cast Nat.div_mul_le_self H q)
    have er : ((R.filter (q ∣ ·)).card:ℝ) ≤ ((H/q:ℕ):ℝ)+1 := by exact_mod_cast e
    linarith
  have all := realcount.trans (sum_le_sum each)
  simp only [sum_add_distrib,div_eq_mul_inv,← mul_sum,one_mul,sum_const,nsmul_eq_mul,mul_one] at all ⊢
  have splitR : (((R.filter (fun b => ∀ q ∈ Q, ¬ q ∣ b)).card:ℝ))+(B.card:ℝ) = R.card := by exact_mod_cast split
  linarith only [all,splitR]

theorem full_atom_common_root_lcm (d e q N : ℕ) (qp : 0 < q)
    (qd : q ∣ d) (qe : q ∣ e)
    (hd : d^2 ≤ N*q) (he : e^2 ≤ N*q) :
    d.lcm e ≤ N := by
  by_cases dz : d=0
  · simp [dz]
  by_cases ez : e=0
  · simp [ez]
  have sq : (d*e)^2 ≤ (N*q)^2 := by
    rw [mul_pow,mul_pow]
    exact Nat.mul_le_mul hd he |>.trans_eq (by ring)
  have prod : d*e ≤ N*q := (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp sq
  have g : q ≤ d.gcd e := Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left e (Nat.pos_of_ne_zero dz)) (Nat.dvd_gcd qd qe)
  have h := (Nat.mul_le_mul_right (d.lcm e) g).trans ((Nat.gcd_mul_lcm d e).le.trans prod)
  exact Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_comm] using h : q*(d.lcm e) ≤ q*N) qp

theorem adaptive_family_support_bound {ι β : Type*} [DecidableEq β]
    (F : Finset ι) (C : ι → Finset β) (S c K : ℝ)
    (sp : 0 < S) (cp : 0 ≤ c) (kp : 0 < K)
    (single : c*S ≤ ∑ d ∈ F, ((C d).card:ℝ))
    (pair : (∑ d ∈ F, ∑ e ∈ F, ((C d ∩ C e).card:ℝ)) ≤ K*S) :
    c^2*S/K ≤ ((F.biUnion C).card:ℝ) := by
  have h := ((pow_le_pow_left₀ (mul_nonneg cp sp.le) single 2).trans
      (family_union_second_moment F C)).trans
      (mul_le_mul_of_nonneg_left pair (Nat.cast_nonneg _))
  apply (div_le_iff₀ kp).mpr
  apply le_of_mul_le_mul_right _ sp
  nlinarith only [h]

theorem adaptive_root_charge {ι β : Type*} [DecidableEq β]
    (F : Finset ι) (I : Finset β) (C : ι → Finset β) (w : ι → ℝ)
    (X : β → ℝ) (σ : ℝ) (sp : 0 < σ)
    (inside : ∀ i ∈ F, C i ⊆ I)
    (charge : ∀ b ∈ I, (∑ i ∈ F, if b ∈ C i then w i else 0) ≤ X b)
    (heavy : ∀ i ∈ F, ∀ b ∈ C i, 1+σ ≤ X b) :
    σ/(1+σ)*(∑ i ∈ F, w i*((C i).card:ℝ)) ≤ ∑ b ∈ I, max (X b-1) 0 := by
  classical
  have p : 0 < 1+σ := by linarith
  have point (b : β) (hb : b ∈ I) :
      σ/(1+σ)*(∑ i ∈ F, if b ∈ C i then w i else 0) ≤ max (X b-1) 0 := by
    by_cases h : ∃ i ∈ F, b ∈ C i
    · obtain ⟨i,hi,hb'⟩ := h
      have e := heavy i hi b hb'
      have h1 := mul_le_mul_of_nonneg_left (charge b hb) (div_nonneg sp.le p.le)
      have h2 : σ/(1+σ)*X b ≤ X b-1 := by
        rw [div_mul_eq_mul_div,div_le_iff₀ p]
        nlinarith only [e]
      exact (h1.trans h2).trans (le_max_left _ _)
    · have e : (∑ i ∈ F, if b ∈ C i then w i else 0) = 0 := by
        apply sum_eq_zero
        intro i hi
        exact if_neg (fun t => h ⟨i,hi,t⟩)
      simp [e,le_max_right]
  have total := sum_le_sum point
  rw [← mul_sum,sum_comm] at total
  have eq (i : ι) (hi : i ∈ F) :
      (∑ b ∈ I, if b ∈ C i then w i else 0) = w i*((C i).card:ℝ) := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (inside i hi)]
    simp [mul_comm]
  rwa [sum_congr rfl eq] at total

theorem prefix_mixed_rank_budget {ι : Type*} [DecidableEq ι]
    (A : Finset ι) (j l : ι → ℕ) :
    2*(A.filter (fun a => 3 ≤ l a)).card+
      (∑ a ∈ A.filter (fun a => l a < 3), l a)+A.sum j =
      ∑ a ∈ A, (j a+min 2 (l a)) := by
  classical
  rw [sum_add_distrib]
  have cardeq : 2*(A.filter (fun a => 3 ≤ l a)).card =
      ∑ a ∈ A.filter (fun a => 3 ≤ l a), 2 := by simp [mul_comm]
  rw [cardeq,sum_filter,sum_filter]
  have eq (a : ι) (_ : a ∈ A) :
      (if 3 ≤ l a then 2 else 0)+(if l a < 3 then l a else 0) = min 2 (l a) := by
    simp only [min_def]
    split_ifs <;> omega
  rw [← sum_add_distrib,sum_congr rfl eq]
  exact Nat.add_comm _ _

theorem anchor_pair_bank_identity (I : Finset ℕ) (profile : ℕ → Prop)
    [DecidablePred profile] (d e : ℕ) :
    (I.filter (fun b => profile b ∧ d ∣ b)) ∩
      (I.filter (fun b => profile b ∧ e ∣ b)) =
      I.filter (fun b => profile b ∧ d.lcm e ∣ b) := by
  ext b
  simp only [mem_inter,mem_filter,Nat.lcm_dvd_iff]
  tauto


/-- Theorem 7, (15): pay the rooted families through the single
actual base penalty, using the expansion (9) of each family's union.
The exact profile makes the same root count at most once per point. -/
theorem anchor_rooted_family_payment
    (F : Finset (ℕ×ℕ)) (I : Finset ℕ) (C E : ℕ×ℕ→Finset ℕ)
    (profile : ℕ→ℕ) (P : ℕ→Finset ℕ) (w B : ℕ→ℝ)
    (σ R : ℝ) (sp : 0<σ) (rp : 0≤R)
    (wp : ∀ p,0≤w p)
    (inside : ∀ e∈F,C e⊆I)
    (bank : ∀ e∈F,∀ b∈C e,profile b=e.1 ∧ e.2∈P b ∧ 1+σ≤B b)
    (load : ∀ b∈I,(P b).sum w≤B b)
    (expansion : ∀ e∈F,R*(E e).card≤(C e).card) :
    σ/(1+σ)*R*(∑ e∈F,w e.2*((E e).card:ℝ))≤
      ∑ b∈I,max (B b-1) 0 := by
  classical
  have charge (b : ℕ) (hb : b∈I) :
      (∑ e∈F,if b∈C e then w e.2 else 0)≤B b := by
    let G := F.filter (fun e=>b∈C e)
    rw [←sum_filter]
    change G.sum (fun e=>w e.2)≤B b
    have inj : ∀ e∈G,∀ f∈G,e.2=f.2→e=f := by
      intro e he f hf eq
      have h := mem_filter.mp he
      have k := mem_filter.mp hf
      exact Prod.ext ((bank e h.1 b h.2).1.symm.trans (bank f k.1 b k.2).1) eq
    have sub : G.image Prod.snd⊆P b := by
      intro p hp
      obtain ⟨e,he,rfl⟩ := mem_image.mp hp
      have h := mem_filter.mp he
      exact (bank e h.1 b h.2).2.1
    calc
      _ = (G.image Prod.snd).sum w := by rw [sum_image inj]
      _ ≤ (P b).sum w := sum_le_sum_of_subset_of_nonneg sub (fun p _ _=>wp p)
      _ ≤ _ := load b hb
  have payment := adaptive_root_charge F I C (fun e=>w e.2) B σ sp inside charge
    (fun e he b hb=>(bank e he b hb).2.2)
  have expand : R*(∑ e∈F,w e.2*((E e).card:ℝ))≤
      ∑ e∈F,w e.2*((C e).card:ℝ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro e he
    have h := mul_le_mul_of_nonneg_left (expansion e he) (wp e.2)
    calc
      _ = w e.2*(R*((E e).card:ℝ)) := by ring
      _ ≤ _ := h
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left expand (div_nonneg sp.le (by linarith))).trans payment

/-- §5 Theorem 6 (10), incremental penalty from expansion (9). -/
theorem anchor_increment_family_payment
    (F : Finset (ℕ×ℕ)) (I : Finset ℕ) (C E : ℕ×ℕ→Finset ℕ)
    (profile : ℕ→ℕ) (P : ℕ→Finset ℕ) (w B T : ℕ→ℝ)
    (R : ℝ) (tp : ∀ b∈I,0≤T b)
    (wp : ∀ p,0≤w p)
    (inside : ∀ e∈F,C e⊆I)
    (bank : ∀ e∈F,∀ b∈C e,profile b=e.1 ∧ e.2∈P b ∧ 1≤B b)
    (load : ∀ b∈I,(P b).sum w≤T b)
    (expansion : ∀ e∈F,R*(E e).card≤(C e).card) :
    R*(∑ e∈F,w e.2*((E e).card:ℝ))≤
      (∑ b∈I,max (B b+T b-1) 0) - ∑ b∈I,max (B b-1) 0 := by
  classical
  have charge (b : ℕ) (hb : b∈I) :
      (∑ e∈F,if b∈C e then w e.2 else 0)≤T b := by
    let G := F.filter (fun e=>b∈C e)
    rw [←sum_filter]
    change G.sum (fun e=>w e.2)≤T b
    have inj : ∀ e∈G,∀ f∈G,e.2=f.2→e=f := by
      intro e he f hf eq
      have h := mem_filter.mp he
      have k := mem_filter.mp hf
      exact Prod.ext ((bank e h.1 b h.2).1.symm.trans (bank f k.1 b k.2).1) eq
    have sub : G.image Prod.snd⊆P b := by
      intro p hp
      obtain ⟨e,he,rfl⟩ := mem_image.mp hp
      have h := mem_filter.mp he
      exact (bank e h.1 b h.2).2.1
    calc
      _ = (G.image Prod.snd).sum w := by rw [sum_image inj]
      _ ≤ (P b).sum w := sum_le_sum_of_subset_of_nonneg sub (fun p _ _=>wp p)
      _ ≤ _ := load b hb
  have expand : R*(∑ e∈F,w e.2*((E e).card:ℝ))≤
      ∑ e∈F,w e.2*((C e).card:ℝ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro e he
    have h := mul_le_mul_of_nonneg_left (expansion e he) (wp e.2)
    calc
      _ = w e.2*(R*((E e).card:ℝ)) := by ring
      _ ≤ _ := h
  have point (b : ℕ) (hb : b∈I) :
      (∑ e∈F,if b∈C e then w e.2 else 0) ≤
        max (B b+T b-1) 0 - max (B b-1) 0 := by
    by_cases sat : 1≤B b
    · rw [max_eq_left (show 0≤B b+T b-1 by linarith [tp b hb]),
          max_eq_left (sub_nonneg.mpr sat)]
      linarith [charge b hb]
    · have zero : (∑ e∈F,if b∈C e then w e.2 else 0) = 0 := by
        apply sum_eq_zero
        intro e he
        exact if_neg (fun h => sat (bank e he b h).2.2)
      rw [zero]
      exact sub_nonneg.mpr (max_le_max (by linarith [tp b hb]) le_rfl)
  have total := sum_le_sum point
  rw [sum_comm,sum_sub_distrib] at total
  refine expand.trans (le_trans (le_of_eq ?_) total)
  apply sum_congr rfl
  intro e he
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (inside e he)]
  simp [mul_comm]

/-- §6 (17), row sum over eligible profile-root pairs from (15). -/
theorem anchor_rooted_row_payment
    (F : Finset (ℕ×ℕ)) (I : Finset ℕ) (A : Finset ℕ) (eligible : ℕ → Finset (ℕ×ℕ))
    (C : ℕ×ℕ→Finset ℕ)
    (profile : ℕ→ℕ) (P : ℕ→Finset ℕ) (w B : ℕ→ℝ)
    (σ R : ℝ) (sp : 0<σ) (rp : 0≤R)
    (wp : ∀ p,0≤w p)
    (inside : ∀ e∈F,C e⊆I)
    (bank : ∀ e∈F,∀ b∈C e,profile b=e.1 ∧ e.2∈P b ∧ 1+σ≤B b)
    (load : ∀ b∈I,(P b).sum w≤B b)
    (sub : ∀ a∈A,eligible a⊆F)
    (expansion : ∀ e∈F,R*(A.filter (fun a=>e∈eligible a)).card≤(C e).card) :
    σ/(1+σ)*R*(∑ a∈A,∑ e∈eligible a,w e.2)≤
      ∑ b∈I,max (B b-1) 0 := by
  classical
  have paid := anchor_rooted_family_payment F I C
    (fun e=>A.filter (fun a=>e∈eligible a)) profile P w B σ R sp rp wp inside bank load expansion
  have eq : (∑ a∈A,∑ e∈eligible a,w e.2) =
      ∑ e∈F,w e.2*((A.filter (fun a=>e∈eligible a)).card:ℝ) := by
    calc
      _ = ∑ a∈A,∑ e∈F,if e∈eligible a then w e.2 else 0 := by
        apply sum_congr rfl
        intro a ha
        rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub a ha)]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro e he
        rw [← sum_filter]
        simp [mul_comm]
  rw [eq]
  exact paid

end
end Erdos708
