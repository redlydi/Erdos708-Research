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
      by_contra! hzero
      have ez : a/j=0 := by omega
      rw [ez,zero_mul] at eq
      omega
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
    · apply prod_primes_dvd _ (fun q hq => (pr q ((union_subset hd he) hq)).1)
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
          gcongr
          exact (fam D hd).2.1
    have e := sum_le_sum bd
    refine e.trans_eq ?_
    dsimp [S]
    simp only [div_eq_mul_inv,one_mul,mul_assoc,← mul_sum]

end
end Erdos708
