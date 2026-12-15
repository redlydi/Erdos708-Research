import Erdos708.AnalyticFiniteInputs
import Erdos708.AnchorFamilies

namespace Erdos708
open Finset
noncomputable section

/-- §5: actual assigned source multiplicity. Dividing by the profile and
anchor is injective; the unused prime supplies the terminal sieve room. -/
theorem slow_anchor_actual_multiplicity :
    ∃ C : ℝ, 0 < C ∧ ∀ (M U h d k : ℕ) (T Q : Finset ℕ),
      2 ≤ U → 0 < h → 0 < d →
      (∀ q ∈ Q, q.Prime ∧ U < q) →
      (∀ a ∈ T, a ∈ window 0 M ∧ h*d ∣ a ∧
        (∀ p ∈ primesTo U, ¬p ∣ a/h) ∧
        k+1 ≤ (Q.filter (· ∣ a/(h*d))).card) →
      (T.card:ℝ) ≤ C*((M:ℝ)/(h*d:ℕ))*
        (∏ p ∈ primesTo U, (1-1/(p:ℝ)))*
        (reciprocalMass Q)^k/(k.factorial:ℝ) := by
  classical
  obtain ⟨C,cp,tail⟩ := anchor_conditional_sifted_tail
  refine ⟨C,cp,?_⟩
  intro M U h d k T Q hu hp dp pr assigned
  let j := h*d
  have jp : 0 < j := Nat.mul_pos hp dp
  let E := (siftRows (window 0 (M/j)) (primesTo U)).filter
    (fun b => k+1 ≤ (Q.filter (· ∣ b)).card)
  have divs (a : ℕ) (ha : a ∈ T) : j ∣ a := (assigned a ha).2.1
  have inc : T.image (· / j) ⊆ E := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    obtain ⟨aw,ad,clean,rank⟩ := assigned a ha
    have ab : 0 < a ∧ a ≤ M := by simpa [window] using aw
    have eq : a/j*j=a := Nat.div_mul_cancel (divs a ha)
    have ap : 0 < a/j := by
      by_contra hn
      have ez : a/j=0 := Nat.eq_zero_of_not_pos hn
      rw [ez,zero_mul] at eq
      exact (Nat.ne_of_gt ab.1) eq.symm
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,rank⟩
    · simp only [window,zero_add,mem_Ioc]
      exact ⟨ap,Nat.div_le_div_right ab.2⟩
    · intro p pP pv
      apply clean p pP
      have e : a/h = (a/j)*d := by
        conv_lhs => rw [← eq]
        rw [show a/j*j=a/j*d*h by dsimp [j]; ring,Nat.mul_div_cancel _ hp]
      rw [e]
      exact pv.trans (dvd_mul_right _ _)
  have inj : Set.InjOn (fun a : ℕ => a/j) (↑T : Set ℕ) := by
    intro a ha b hb eq
    have ea := Nat.div_mul_cancel (divs a ha)
    have eb := Nat.div_mul_cancel (divs b hb)
    change a/j=b/j at eq
    rw [eq,eb] at ea
    exact ea.symm
  have card : T.card ≤ E.card := by
    calc
      _ = (T.image (· / j)).card := (card_image_of_injOn inj).symm
      _ ≤ _ := card_le_card inc
  have e := tail (M/j) U k Q hu pr
  have realcard : (T.card:ℝ) ≤ E.card := by exact_mod_cast card
  have quotient : ((M/j:ℕ):ℝ) ≤ (M:ℝ)/(j:ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast jp : (0:ℝ)<j)).mpr
    exact_mod_cast Nat.div_mul_le_self M j
  have vn : 0 ≤ ∏ p ∈ primesTo U, (1-1/(p:ℝ)) := by
    apply prod_nonneg
    intro p hp
    have r : (2:ℝ)≤p := by exact_mod_cast (mem_filter.mp hp).2.two_le
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  have mn : 0 ≤ reciprocalMass Q := sum_nonneg fun _ _ => by positivity
  refine realcard.trans (e.trans ?_)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left quotient cp.le) vn) (pow_nonneg mn k))
    (by positivity)

/-- §5: first and second moments for actual exact-profile banks.
G is a reserved quotient length (at least U^4200); the common root and
square bound ensure every intersection has quotient length at least G. -/
theorem slow_anchor_actual_moments :
    ∃ C : ℝ, 0 < C ∧ ∀ (s M h U G N p R : ℕ)
      (P : Finset ℕ) (F : Finset (Finset ℕ)),
      0 < h → 0 < p → 2 ≤ U → 20 ≤ Real.log (U:ℝ) →
      Real.exp (4200*Real.log (U:ℝ)) ≤ G → h*G*N ≤ M →
      (∀ q ∈ P, q.Prime ∧ U < q) →
      (∀ D ∈ F, D ⊆ P ∧ D.card ≤ R ∧ p ∈ D ∧ (D.prod id)^2 ≤ N*p) →
      let V := ∏ q ∈ primesTo U, (1-1/(q:ℝ))
      let H := (M:ℝ)/h
      let S := H*V*∑ D ∈ F, 1/((D.prod id:ℕ):ℝ)
      let banks := fun D : Finset ℕ => (window s M).filter
        (fun b => h*D.prod id ∣ b ∧ ∀ q ∈ primesTo U, ¬q ∣ b/h)
      S/2 ≤ ∑ D ∈ F, ((banks D).card:ℝ) ∧
      (∑ D ∈ F, ∑ E ∈ F, ((banks D ∩ banks E).card:ℝ)) ≤
        C*(2:ℝ)^R*Real.exp (reciprocalMass P)*S := by
  classical
  obtain ⟨C,cp,upper⟩ := selberg_short_window_mertens
  refine ⟨C,cp,?_⟩
  intro s M h U G N p R P F hp pp hu ul reserve capacity pr fam V H S banks
  have gr : (0:ℝ) < G := (Real.exp_pos _).trans_le reserve
  have gp : 0 < G := by exact_mod_cast gr
  have uG : (U:ℝ) ≤ G := by
    calc
      (U:ℝ) = Real.exp (Real.log (U:ℝ)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (4200*Real.log (U:ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ G := reserve
  have vn : 0 ≤ V := by
    apply prod_nonneg
    intro q hq
    have r : (2:ℝ) ≤ q := by exact_mod_cast (mem_filter.mp hq).2.two_le
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  have pos (D : Finset ℕ) (hd : D ⊆ P) : 0 < D.prod id :=
    prod_pos fun q hq => (pr q (hd hq)).1.pos
  have lcm_eq (D E : Finset ℕ) (hd : D ⊆ P) (he : E ⊆ P) :
      (D.prod id).lcm (E.prod id) = (D ∪ E).prod id := by
    apply Nat.dvd_antisymm
    · exact Nat.lcm_dvd (prod_dvd_prod_of_subset D (D∪E) id subset_union_left)
        (prod_dvd_prod_of_subset E (D∪E) id subset_union_right)
    · apply prod_primes_dvd _ (fun q hq => (pr q ((union_subset hd he) hq)).1.prime)
      intro q hq
      rcases mem_union.mp hq with hq|hq
      · exact (dvd_prod_of_mem id hq).trans (Nat.dvd_lcm_left _ _)
      · exact (dvd_prod_of_mem id hq).trans (Nat.dvd_lcm_right _ _)
  have free (D : Finset ℕ) (hd : D ⊆ P) (q : ℕ) (hq : q ∈ primesTo U) :
      ¬q ∣ D.prod id := by
    have qp := (mem_filter.mp hq).2
    have qu : q ≤ U := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hq).1)
    have aux (J : Finset ℕ) (js : J ⊆ D) : ¬q ∣ J.prod id := by
      induction J using Finset.induction_on with
      | empty => simpa using qp.not_dvd_one
      | @insert j J hj ih =>
        rw [prod_insert hj]
        intro dv
        rcases qp.dvd_mul.mp dv with dv|dv
        · have eq := (Nat.prime_dvd_prime_iff_eq qp (pr j (hd (js (mem_insert_self _ _)))).1).mp dv
          have jU := (pr j (hd (js (mem_insert_self _ _)))).2
          rw [← eq] at jU
          exact (not_lt_of_ge qu) jU
        · exact ih (fun x hx => js (mem_insert_of_mem hx)) dv
    exact aux D (fun _ hx => hx)
  have quotient (D : Finset ℕ) (hd : D ⊆ P) :
      (banks D).card = (siftRows
        (Ioc ⌊(s:ℝ)/(h*D.prod id:ℕ)⌋₊
          ⌊(s:ℝ)/(h*D.prod id:ℕ)+(M:ℝ)/(h*D.prod id:ℕ)⌋₊) (primesTo U)).card := by
    have e := anchor_exact_profile_quotient s M h (D.prod id) (primesTo U) hp (pos D hd)
      (fun q hq => (mem_filter.mp hq).2) (free D hd)
    rw [Nat.floor_div_eq_div,← add_div,← Nat.cast_add,Nat.floor_div_eq_div]
    exact e
  have length (D : Finset ℕ) (hd : D ⊆ P) (dn : D.prod id ≤ N) :
      (G:ℝ) ≤ (M:ℝ)/(h*D.prod id:ℕ) := by
    apply (le_div_iff₀ (by exact_mod_cast Nat.mul_pos hp (pos D hd) : (0:ℝ)<(h*D.prod id:ℕ))).mpr
    have e := (Nat.mul_le_mul_left (h*G) dn).trans capacity
    exact_mod_cast (show G*(h*D.prod id) ≤ M by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using e)
  have root (D : Finset ℕ) (hd : D ∈ F) : p ∣ D.prod id :=
    dvd_prod_of_mem id (fam D hd).2.2.1
  have common (D E : Finset ℕ) (hd : D ∈ F) (he : E ∈ F) :
      (D.prod id).lcm (E.prod id) ≤ N :=
    full_atom_common_root_lcm (D.prod id) (E.prod id) p N pp (root D hd) (root E he)
      (fam D hd).2.2.2 (fam E he).2.2.2
  have single (D : Finset ℕ) (hd : D ∈ F) :
      (1/2:ℝ)*(H*V/(D.prod id:ℕ)) ≤ (banks D).card := by
    have sub := (fam D hd).1
    have dn : D.prod id ≤ N := by simpa using common D D hd hd
    have e := slow_sieve_fixed_lower U ((s:ℝ)/(h*D.prod id:ℕ))
      ((M:ℝ)/(h*D.prod id:ℕ)) hu ul (by positivity) (reserve.trans (length D sub dn))
    rw [← quotient D sub] at e
    convert e using 1
    dsimp [H,V]
    push_cast
    ring
  have pair (D E : Finset ℕ) (hd : D ∈ F) (he : E ∈ F) :
      ((banks D ∩ banks E).card:ℝ) ≤ C*(H*V)/(((D.prod id).lcm (E.prod id)):ℕ) := by
    have js := union_subset (fam D hd).1 (fam E he).1
    have eq := lcm_eq D E (fam D hd).1 (fam E he).1
    have inter : banks D ∩ banks E = banks (D∪E) := by
      ext b
      simp only [banks,mem_inter,mem_filter]
      rw [← eq,← Nat.lcm_mul_left,Nat.lcm_dvd_iff]
      tauto
    have dn : (D∪E).prod id ≤ N := by rw [← eq]; exact common D E hd he
    have e := upper ((s:ℝ)/(h*(D∪E).prod id:ℕ)) ((M:ℝ)/(h*(D∪E).prod id:ℕ))
      (U:ℝ) (by positivity) (by exact_mod_cast hu) (uG.trans (length _ js dn))
    rw [Nat.floor_natCast,← quotient _ js] at e
    rw [inter]
    refine e.trans_eq ?_
    dsimp [H,V]
    rw [eq]
    push_cast
    ring
  have Hn : 0 ≤ H := by dsimp [H]; positivity
  have Hvn := mul_nonneg Hn vn
  constructor
  · have e := sum_le_sum single
    dsimp [S]
    rw [show (H*V*∑ D∈F,1/((D.prod id:ℕ):ℝ))/2 =
        ∑ D∈F,(1/2:ℝ)*(H*V/(D.prod id:ℕ)) by rw [mul_sum]; simp only [div_eq_mul_inv,one_mul,← sum_mul,← mul_sum]; ring]
    exact e
  · have bd (D : Finset ℕ) (hd : D ∈ F) :
        (∑ E∈F, ((banks D∩banks E).card:ℝ)) ≤
          C*(2:ℝ)^R*Real.exp (reciprocalMass P)*(H*V/((D.prod id:ℕ):ℝ)) := by
      have a := sum_le_sum (fun E he => pair D E hd he)
      have b := anchor_reciprocal_lcm_sum P D F (fun q hq => (pr q hq).1)
        (fam D hd).1 (fun E he => (fam E he).1)
      calc
        _ ≤ C*(H*V)*∑ E∈F,1/(((D.prod id).lcm (E.prod id):ℕ):ℝ) := by
          simpa only [mul_sum,div_eq_mul_inv,one_mul] using a
        _ ≤ C*(H*V)*((2:ℝ)^D.card*Real.exp (reciprocalMass P)/(D.prod id:ℕ)) :=
          mul_le_mul_of_nonneg_left b (mul_nonneg cp.le Hvn)
        _ ≤ _ := by
          rw [show C*(H*V)*((2:ℝ)^D.card*Real.exp (reciprocalMass P)/(D.prod id:ℕ)) =
            C*(2:ℝ)^D.card*Real.exp (reciprocalMass P)*(H*V/(D.prod id:ℕ)) by ring]
          gcongr <;> first | exact (fam D hd).2.1 | norm_num
    have e := sum_le_sum bd
    refine e.trans_eq ?_
    dsimp [S]
    simp only [div_eq_mul_inv,one_mul,mul_assoc,← mul_sum]

/-- §5 rank pruning with the fixed sieve reserve made explicit.
The same discarded cheapest factors provide both k+1 unused primes for
the multiplicity estimate and an arbitrarily large fixed power of U for
all common-root intersections. The cutoff constant is enlarged, not the
rank strip or price threshold weakened. -/
theorem slow_rank_strip_reserved_anchor (δ A : ℝ) (dp : 0 < δ) (du : δ ≤ 1) (ap : 0 ≤ A)
    (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X μ θ s : ℝ) (m U N : ℕ) (S : Finset ℕ) (z : ℕ → ℝ),
      0 < X → 1 ≤ Real.log X → 0 ≤ μ → μ ≤ A*Real.log X →
      C*Real.log X ≤ m → m ≤ S.card → S.card < 2*m →
      2 ≤ U → (∀ p ∈ S, p.Prime ∧ U < p) → S.prod id ≤ N →
      (∀ p ∈ S, 0 ≤ z p) → 0 ≤ s → s < 1 →
      2+δ < s+S.sum z → 0 ≤ θ →
      (θ*S.card ≤ δ/64 ∨ ∀ p ∈ S, θ ≤ z p) →
      let k := ⌊δ/64*m/2⌋₊
      (2:ℝ)^(2*m)*Real.exp μ*X^12*μ^k ≤ k.factorial ∧
      ∃ O ⊆ S, k+j+1 ≤ O.card ∧ ∃ D ⊆ S \ O, D.Nonempty ∧ D.card < 2*m ∧
        1+δ/4 < s+D.sum z ∧ ∀ p ∈ D, θ ≤ z p ∧ (D.prod id)^2 ≤ (N/U^j)*p := by
  classical
  obtain ⟨C,cp,cut⟩ := slow_rank_cutoff (δ/64) A (by positivity) ap
  let C' := max C (2*((j:ℝ)+2)/(δ/64))
  have C'p : 0 < C' := cp.trans_le (le_max_left _ _)
  refine ⟨C',C'p,?_⟩
  intro X μ θ s m U N S z xp xl mn ma cm ms sm hu pr size pos sp su over tp test k
  have cm' : C*Real.log X ≤ m :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans cm
  obtain ⟨_,_,gain⟩ := cut X μ m xp xl mn ma cm'
  have large : 2*((j:ℝ)+2) ≤ δ/64*m := by
    have d : 2*((j:ℝ)+2)/(δ/64) ≤ C' := le_max_right _ _
    have c := (div_le_iff₀ (by positivity : 0 < δ/64)).mp d
    have e : C' ≤ (m:ℝ) := by
      exact (le_mul_of_one_le_right C'p.le xl).trans cm
    exact c.trans (by nlinarith only [mul_le_mul_of_nonneg_right e (show 0 ≤ δ/64 by positivity)])
  have ku : (k:ℝ) ≤ δ/64*m/2 := Nat.floor_le (by positivity)
  have quota : (⌊δ/64*m⌋₊:ℝ) ≤ δ/64*S.card :=
    (Nat.floor_le (by positivity : 0 ≤ δ/64*m)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ms) (by positivity))
  have count : k+j+1 ≤ ⌊δ/64*m⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith only [large,ku]
  have light (T : Finset ℕ) (ts : T ⊆ S) :
      (T.filter (fun p => z p < θ)).sum z ≤ δ/64 := by
    rcases test with cheap | allHigh
    · let L := T.filter (fun p => z p < θ)
      have ls : L ⊆ S := (filter_subset _ _).trans ts
      calc
        _ ≤ ∑ _p ∈ L, θ := sum_le_sum fun p hp => (mem_filter.mp hp).2.le
        _ = θ*L.card := by rw [sum_const,nsmul_eq_mul,mul_comm]
        _ ≤ θ*S.card := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ls)) tp
        _ ≤ _ := cheap
    · have e : T.filter (fun p => z p < θ) = ∅ := by
        apply not_nonempty_iff_eq_empty.mp
        rintro ⟨p,hp⟩
        exact (not_lt_of_ge (allHigh p (ts (mem_filter.mp hp).1))) (mem_filter.mp hp).2
      rw [e,sum_empty]
      positivity
  obtain ⟨O,os,oe,D,sub,ne,sat,root⟩ :=
    slow_pruned_anchor S z s δ θ _ (fun p hp => (pr p hp).1) pos sp su dp du over quota light
  have oc : k+j+1 ≤ O.card := count.trans oe.ge
  have ds : D ⊆ S := fun p hp => (mem_sdiff.mp (sub hp)).1
  have prodO : U^j ≤ O.prod id := by
    calc
      U^j ≤ U^O.card := Nat.pow_le_pow_right (by omega : 0 < U) (by omega)
      _ = ∏ _p ∈ O, U := by simp
      _ ≤ O.prod id := Finset.prod_le_prod' (fun p hp => (pr p (os hp)).2.le)
  have prodLeft : (S \ O).prod id ≤ N/U^j := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < U^j)).mpr
    calc
      _ ≤ (S \ O).prod id * O.prod id := Nat.mul_le_mul_left _ prodO
      _ = S.prod id := prod_sdiff os
      _ ≤ N := size
  refine ⟨gain,O,os,oc,D,sub,ne,(card_le_card ds).trans_lt sm,sat,?_⟩
  intro p hp
  exact ⟨(root p hp).1,(root p hp).2.trans (Nat.mul_le_mul_right p prodLeft)⟩


/-- §5 (7): actual assigned rows in one common-root rank strip expand
into the union of the exact-profile target banks by the factorial gain.
No first/second moment or multiplicity estimate is assumed. -/
theorem slow_anchor_strip_expansion :
    ∃ C : ℝ, 0 < C ∧ ∀ (s M h U G N p R k : ℕ) (X : ℝ)
      (P : Finset ℕ) (F : Finset (Finset ℕ))
      (T : Finset ℕ) (rows : Finset ℕ → Finset ℕ),
      0 < h → 0 < p → 2 ≤ U → 20 ≤ Real.log (U:ℝ) →
      Real.exp (4200*Real.log (U:ℝ)) ≤ G → h*G*N ≤ M →
      0 < X → (∀ q ∈ P, q.Prime ∧ U < q) →
      (∀ D ∈ F, D ⊆ P ∧ D.card ≤ R ∧ p ∈ D ∧ (D.prod id)^2 ≤ N*p) →
      T ⊆ F.biUnion rows →
      (∀ D ∈ F, ∀ a ∈ rows D, a ∈ window 0 M ∧ h*D.prod id ∣ a ∧
        (∀ q ∈ primesTo U, ¬q ∣ a/h) ∧
        k+1 ≤ (P.filter (· ∣ a/(h*D.prod id))).card) →
      (2:ℝ)^R*Real.exp (reciprocalMass P)*X^12*(reciprocalMass P)^k ≤ k.factorial →
      let banks := fun D : Finset ℕ => (window s M).filter
        (fun v => h*D.prod id ∣ v ∧ ∀ q ∈ primesTo U, ¬q ∣ v/h)
      X^12/C*(T.card:ℝ) ≤ ((F.biUnion banks).card:ℝ) := by
  classical
  obtain ⟨C₁,c₁,mult⟩ := slow_anchor_actual_multiplicity
  obtain ⟨C₂,c₂,moment⟩ := slow_anchor_actual_moments
  refine ⟨4*C₁*C₂,by positivity,?_⟩
  intro s M h U G N p R k X P F T rows hp pp hu ul reserve capacity xp pr fam cover assigned gain banks
  let V := ∏ q ∈ primesTo U, (1-1/(q:ℝ))
  let H := (M:ℝ)/h
  let μ := reciprocalMass P
  let S := H*V*∑ D ∈ F, 1/((D.prod id:ℕ):ℝ)
  let g := (2:ℝ)^R*Real.exp μ
  let b := μ^k/(k.factorial:ℝ)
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
    have e := mult M U h (D.prod id) k (rows D) P hu hp dp pr (assigned D hd)
    refine e.trans_eq ?_
    dsimp [H,V,μ,b]
    push_cast
    ring
  have tc : (T.card:ℝ) ≤ ∑ D ∈ F, ((rows D).card:ℝ) := by
    exact_mod_cast (card_le_card cover).trans (Finset.card_biUnion_le (s := F) (t := rows))
  have mass : (T.card:ℝ) ≤ C₁*S*b := by
    refine tc.trans ((sum_le_sum each).trans_eq ?_)
    simp only [S,mul_sum,sum_mul]
    apply sum_congr rfl
    intro D hd
    ring
  have moments : S/2 ≤ ∑ D ∈ F, ((banks D).card:ℝ) ∧
      (∑ D ∈ F, ∑ E ∈ F, ((banks D ∩ banks E).card:ℝ)) ≤ K*S := by
    have e := moment s M h U G N p R P F hp pp hu ul reserve capacity pr fam
    simpa only [K,g,mul_assoc] using e
  have gg : X^12*g*b ≤ 1 := by
    dsimp [b]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ))).mpr
    simpa only [one_mul,g,μ,mul_assoc,mul_left_comm,mul_comm] using gain
  have bound : X^12*K*(T.card:ℝ) ≤ C₁*C₂*S := by
    calc
      _ ≤ X^12*K*(C₁*S*b) := mul_le_mul_of_nonneg_left mass (by positivity)
      _ = (C₁*C₂*S)*(X^12*g*b) := by dsimp [K]; ring
      _ ≤ (C₁*C₂*S)*1 := mul_le_mul_of_nonneg_left gg (by positivity)
      _ = _ := mul_one _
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
    calc
      _ = (X^12*K*(T.card:ℝ))/(4*C₁*C₂) := by ring
      _ ≤ (C₁*C₂*S)/(4*C₁*C₂) := div_le_div_of_nonneg_right bound (by positivity)
      _ = (1/2:ℝ)^2*S := by field_simp [c₁.ne',c₂.ne'] <;> ring


/-- §5 (7): sum actual bank expansions over roots and disjoint profiles,
charging each target root only once to the actual hinge penalty. -/
theorem slow_anchor_strip_payment :
    ∃ C : ℝ, 0 < C ∧ ∀ (s M U G R k : ℕ) (X σ θ : ℝ)
      (P I : Finset ℕ) (F : Finset (ℕ×ℕ))
      (D : ℕ×ℕ → Finset (Finset ℕ)) (T : ℕ×ℕ → Finset ℕ)
      (rows : ℕ×ℕ → Finset ℕ → Finset ℕ) (N profile : ℕ → ℕ)
      (Q : ℕ → Finset ℕ) (z Z : ℕ → ℝ),
      2 ≤ U → 20 ≤ Real.log (U:ℝ) →
      Real.exp (4200*Real.log (U:ℝ)) ≤ G →
      0 < X → 0 < σ → 0 < θ →
      (∀ q ∈ P, q.Prime ∧ U < q) →
      (∀ e ∈ F, 0 < e.1 ∧ 0 < e.2 ∧ e.1*G*N e.1 ≤ M ∧ θ ≤ z e.2) →
      (∀ e ∈ F, ∀ A ∈ D e, A ⊆ P ∧ A.card ≤ R ∧ e.2 ∈ A ∧
        (A.prod id)^2 ≤ N e.1*e.2) →
      (∀ e ∈ F, T e ⊆ (D e).biUnion (rows e)) →
      (∀ e ∈ F, ∀ A ∈ D e, ∀ a ∈ rows e A,
        a ∈ window 0 M ∧ e.1*A.prod id ∣ a ∧
        (∀ q ∈ primesTo U, ¬q ∣ a/e.1) ∧
        k+1 ≤ (P.filter (· ∣ a/(e.1*A.prod id))).card) →
      (2:ℝ)^R*Real.exp (reciprocalMass P)*X^12*(reciprocalMass P)^k ≤ k.factorial →
      (∀ q, 0 ≤ z q) →
      (∀ v ∈ I, (Q v).sum z ≤ Z v) →
      (∀ e ∈ F, ∀ A ∈ D e, ∀ v ∈ window s M,
        e.1*A.prod id ∣ v → (∀ q ∈ primesTo U, ¬q ∣ v/e.1) →
        v ∈ I ∧ profile v = e.1 ∧ e.2 ∈ Q v ∧ 1+σ ≤ Z v) →
      (σ/(1+σ))*(X^12/C)*θ*(∑ e ∈ F, ((T e).card:ℝ)) ≤
        ∑ v ∈ I, max (Z v-1) 0 := by
  classical
  obtain ⟨C,cp,expand⟩ := slow_anchor_strip_expansion
  refine ⟨C,cp,?_⟩
  intro s M U G R k X σ θ P I F D T rows N profile Q z Z hu ul reserve xp sp tp pr
    roots fam cover assigned gain zn load bank
  let banks := fun (e : ℕ×ℕ) (A : Finset ℕ) => (window s M).filter
    (fun v => e.1*A.prod id ∣ v ∧ ∀ q ∈ primesTo U, ¬q ∣ v/e.1)
  let Cbank := fun e => (D e).biUnion (banks e)
  have expansion (e : ℕ×ℕ) (he : e ∈ F) :
      (X^12/C)*((T e).card:ℝ) ≤ ((Cbank e).card:ℝ) :=
    expand s M e.1 U G (N e.1) e.2 R k X P (D e) (T e) (rows e)
      (roots e he).1 (roots e he).2.1 hu ul reserve (roots e he).2.2.1
      xp pr (fam e he) (cover e he) (assigned e he) gain
  have info (e : ℕ×ℕ) (he : e ∈ F) (v : ℕ) (hv : v ∈ Cbank e) :
      v ∈ I ∧ profile v = e.1 ∧ e.2 ∈ Q v ∧ 1+σ ≤ Z v := by
    obtain ⟨A,hA,hv⟩ := mem_biUnion.mp hv
    obtain ⟨hw,hd,hq⟩ := mem_filter.mp hv
    exact bank e he A hA v hw hd hq
  have paid := anchor_rooted_family_payment F I Cbank T profile Q z Z σ (X^12/C)
    sp (by positivity) zn (fun e he v hv => (info e he v hv).1)
    (fun e he v hv => (info e he v hv).2) load expansion
  have w : θ*(∑ e ∈ F, ((T e).card:ℝ)) ≤
      ∑ e ∈ F, z e.2*((T e).card:ℝ) := by
    rw [mul_sum]
    exact sum_le_sum fun e he => mul_le_mul_of_nonneg_right (roots e he).2.2.2 (Nat.cast_nonneg _)
  calc
    _ = (σ/(1+σ)*(X^12/C))*(θ*(∑ e ∈ F, ((T e).card:ℝ))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left w (by positivity)).trans paid


/-- §5: summation of the full discarded prices in the two dyadic rank
bands, retaining the powers B^(-5) and ell^(-8) before the strip count. -/
theorem slow_two_rank_price_sums
    (J₁ J₂ A₁ A₂ : Finset ℕ) (T₁ T₂ : ℕ → Finset ℕ) (Z : ℕ → ℝ)
    (B ell n C₁ C₂ W : ℝ)
    (bp : 1 ≤ B) (ep : 0 < ell) (np : 0 ≤ n)
    (c₁ : 0 ≤ C₁) (c₂ : 0 ≤ C₂) (wp : 0 ≤ W)
    (cover₁ : A₁ ⊆ J₁.biUnion T₁) (cover₂ : A₂ ⊆ J₂.biUnion T₂)
    (rank₁ : ∀ i ∈ J₁, B^12*((T₁ i).card:ℝ) ≤ C₁*n*B^4)
    (rank₂ : ∀ i ∈ J₂, ell^12*((T₂ i).card:ℝ) ≤ C₂*n*ell^3)
    (price₁ : ∀ a ∈ A₁, Z a ≤ 1+B^3)
    (price₂ : ∀ a ∈ A₂, Z a ≤ W*ell) :
    B^5*(A₁.sum Z) ≤ 2*C₁*n*J₁.card ∧
    ell^8*(A₂.sum Z) ≤ W*C₂*n*J₂.card := by
  classical
  have total (J A : Finset ℕ) (T : ℕ → Finset ℕ) (X L : ℝ)
      (xn : 0 ≤ X) (cov : A ⊆ J.biUnion T)
      (rank : ∀ i ∈ J, X^12*((T i).card:ℝ) ≤ L) :
      X^12*(A.card:ℝ) ≤ L*J.card := by
    have hc : (A.card:ℝ) ≤ ∑ i ∈ J, ((T i).card:ℝ) := by
      exact_mod_cast (card_le_card cov).trans (Finset.card_biUnion_le (s := J) (t := T))
    calc
      _ ≤ X^12*∑ i ∈ J, ((T i).card:ℝ) :=
        mul_le_mul_of_nonneg_left hc (pow_nonneg xn _)
      _ = ∑ i ∈ J, X^12*((T i).card:ℝ) := mul_sum _ _ _
      _ ≤ ∑ _i ∈ J, L := sum_le_sum rank
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
  have bc : 0 < B := by linarith
  have count₁ := total J₁ A₁ T₁ B (C₁*n*B^4) bc.le cover₁ rank₁
  have count₂ := total J₂ A₂ T₂ ell (C₂*n*ell^3) ep.le cover₂ rank₂
  have p₁ : A₁.sum Z ≤ 2*B^3*(A₁.card:ℝ) := by
    have b3 : 1 ≤ B^3 := one_le_pow₀ bp
    calc
      _ ≤ ∑ _a ∈ A₁, 2*B^3 := sum_le_sum fun a ha => (price₁ a ha).trans (by linarith)
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
  have p₂ : A₂.sum Z ≤ W*ell*(A₂.card:ℝ) := by
    calc
      _ ≤ ∑ _a ∈ A₂, W*ell := sum_le_sum price₂
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
  constructor
  · apply (mul_le_mul_right (by positivity : 0 < B^4)).mp
    calc
      _ ≤ (B^5*(2*B^3*(A₁.card:ℝ)))*B^4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p₁ (by positivity)) (by positivity)
      _ = 2*(B^12*(A₁.card:ℝ)) := by ring
      _ ≤ 2*((C₁*n*B^4)*J₁.card) := mul_le_mul_of_nonneg_left count₁ (by norm_num)
      _ = _ := by ring
  · apply (mul_le_mul_right (by positivity : 0 < ell^3)).mp
    calc
      _ ≤ (ell^8*(W*ell*(A₂.card:ℝ)))*ell^3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p₂ (by positivity)) (by positivity)
      _ = W*(ell^12*(A₂.card:ℝ)) := by ring
      _ ≤ W*((C₂*n*ell^3)*J₂.card) := mul_le_mul_of_nonneg_left count₂ wp
      _ = _ := by ring


/-- §5: obtain an actual anchor of a retained source row. The omitted
prime witnesses survive division by the anchor and its exact profile,
and the reserved common-root bank fits the original interval length. -/
theorem slow_rank_strip_actual_anchor (δ A : ℝ) (dp : 0 < δ) (du : δ ≤ 1) (ap : 0 ≤ A)
    (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X θ s : ℝ) (M a h m U : ℕ) (P : Finset ℕ) (z : ℕ → ℝ),
      0 < X → 1 ≤ Real.log X → reciprocalMass P ≤ A*Real.log X →
      C*Real.log X ≤ m → 2 ≤ U → 0 < h → a ∈ window 0 M → h ∣ a →
      (∀ q ∈ P, q.Prime ∧ U < q) → (∀ q ∈ P, 0 ≤ z q) →
      0 ≤ s → s < 1 → 0 ≤ θ →
      let S := P.filter (· ∣ a/h)
      m ≤ S.card → S.card < 2*m → 2+δ < s+S.sum z →
      (θ*S.card ≤ δ/64 ∨ ∀ q ∈ S, θ ≤ z q) →
      let k := ⌊δ/64*m/2⌋₊
      let N := M/h/U^j
      (2:ℝ)^(2*m)*Real.exp (reciprocalMass P)*X^12*(reciprocalMass P)^k ≤ k.factorial ∧
      h*U^j*N ≤ M ∧ ∃ D ⊆ S, D.Nonempty ∧ D.card < 2*m ∧
        1+δ/4 < s+D.sum z ∧ h*D.prod id ∣ a ∧
        k+1 ≤ (P.filter (· ∣ a/(h*D.prod id))).card ∧
        ∀ p ∈ D, θ ≤ z p ∧ (D.prod id)^2 ≤ N*p := by
  classical
  obtain ⟨C,cp,cut⟩ := slow_rank_strip_reserved_anchor δ A dp du ap j
  refine ⟨C,cp,?_⟩
  intro X θ s M a h m U P z xp xl mu cm hu hp aw hd pr zn sp su tn S ms sm over test k N
  have ab : 0 < a ∧ a ≤ M := by simpa [window] using aw
  have aq : 0 < a/h := Nat.div_pos (Nat.le_of_dvd ab.1 hd) hp
  have mn : 0 ≤ reciprocalMass P := sum_nonneg fun _ _ => by positivity
  have ss : S ⊆ P := filter_subset _ _
  have prodDvd (J : Finset ℕ) (js : J ⊆ S) : J.prod id ∣ a/h := by
    apply prod_primes_dvd _ (fun q hq => (pr q (ss (js hq))).1.prime)
    intro q hq
    exact (mem_filter.mp (js hq)).2
  have size : S.prod id ≤ M/h :=
    (Nat.le_of_dvd aq (prodDvd S (fun _ hx => hx))).trans (Nat.div_le_div_right ab.2)
  obtain ⟨gain,O,os,oc,D,ds,ne,dc,sat,root⟩ :=
    cut X (reciprocalMass P) θ s m U (M/h) S z xp xl mn mu cm ms sm hu
      (fun q hq => pr q (ss hq)) size (fun q hq => zn q (ss hq)) sp su over tn test
  have sub : D ⊆ S := fun q hq => (mem_sdiff.mp (ds hq)).1
  have dis : Disjoint D O := Finset.disjoint_left.mpr fun q hq ho =>
    (mem_sdiff.mp (ds hq)).2 ho
  have combined : D.prod id * O.prod id ∣ a/h := by
    rw [← prod_union dis]
    exact prodDvd _ (union_subset sub os)
  obtain ⟨v,hv⟩ := combined
  have pos : 0 < D.prod id := prod_pos fun q hq => (pr q (ss (sub hq))).1.pos
  have eq : a = (O.prod id*v)*(h*D.prod id) := by
    calc
      a = (a/h)*h := (Nat.div_mul_cancel hd).symm
      _ = _ := by rw [hv]; ring
  have ad : h*D.prod id ∣ a := by
    refine ⟨O.prod id*v,?_⟩
    rw [eq,mul_comm]
  have quo : a/(h*D.prod id) = O.prod id*v := by
    rw [eq,Nat.mul_div_cancel _ (Nat.mul_pos hp pos)]
  have inc : O ⊆ P.filter (· ∣ a/(h*D.prod id)) := by
    intro q hq
    refine mem_filter.mpr ⟨ss (os hq),?_⟩
    rw [quo]
    exact (dvd_prod_of_mem id hq).trans (dvd_mul_right _ _)
  have capacity : h*U^j*N ≤ M := by
    calc
      _ = (M/h/U^j*U^j)*h := by dsimp [N]; ring
      _ ≤ (M/h)*h := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ ≤ M := Nat.div_mul_le_self _ _
  exact ⟨gain,capacity,D,sub,ne,dc,sat,ad,(by omega : k+1 ≤ O.card).trans
    (card_le_card inc),root⟩

end
end Erdos708
