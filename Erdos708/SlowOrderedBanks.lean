import Erdos708.AnalyticFiniteInputs
import Erdos708.AnchorFamilies
import Erdos708.SlowLowRank
import Erdos708.Atoms
import Erdos708.SlowParameterBudgets
import Mathlib.Data.Real.Sqrt

namespace Erdos708
open Finset
noncomputable section

/-- §6: replace actual ordered short common-root intersections by
coprime quotient windows, then apply the ordered reciprocal estimate. -/
theorem slow_actual_ordered_short_banks (s M h U p : ℕ) (P F : Finset ℕ)
    (T L r : ℝ) (hp : 0 < h) (pp : p.Prime) (pu : U < p) (hu : 2 ≤ U)
    (rp : 0 < r) (room : 3 ≤ L/(26*r))
    (sqT : T^2 = (M:ℝ)/(h*p:ℕ))
    (scale : Real.exp (L/13)*(U:ℝ) ≤ T)
    (pr : ∀ q ∈ P, q.Prime)
    (us : ∀ u ∈ F, 0 < u ∧ (u:ℝ) ≤ T)
    (rough : ∀ u ∈ F, ∀ q : ℕ, q.Prime → q ∣ u → U < q)
    (fac : ∀ u ∈ F, ∃ D : Finset ℕ, D ⊆ P ∧ (D.card:ℝ) ≤ r ∧ D.prod id=u) :
    let V := fun (u : ℕ) => F.filter (fun (v : ℕ) => u ≤ v ∧ T^2*(u.gcd v:ℝ)/u/v < U)
    let banks := fun u : ℕ => (window s M).filter (fun b =>
      h*(p*u) ∣ b ∧ ∀ q ∈ primesTo U, ¬q ∣ b/h)
    let K := 14/(L/(26*r))*Real.exp (reciprocalMass P)
    (∑ u ∈ F, ∑ v ∈ V u, ((banks u ∩ banks v).card:ℝ)) ≤
      (∑ u ∈ F, 144*(T^2/u))*(K*(1+1/Real.log 2)) := by
  classical
  intro V banks K
  let z := fun u v : ℕ => (s:ℝ)/(h*(p*(u*v)):ℕ)
  have ul : (0:ℝ) < U := by positivity
  have lp : 0 < L := by
    have rr : 0 < 26*r := by positivity
    have b := (le_div_iff₀ rr).mp room
    nlinarith
  have ar (u : ℕ) (uf : u ∈ F) (v : ℕ) (vf : v ∈ V u) :
      u.Coprime v ∧ Real.exp (L/13) ≤ (v:ℝ) ∧ T^2/u/v ≤ U := by
    obtain ⟨hv,ord,short⟩ := mem_filter.mp vf
    exact slow_short_pair_arithmetic u v T U L (us u uf).1 (us v hv).1
      (us u uf).2 (us v hv).2 ul scale
      (fun q qp qd => by exact_mod_cast rough u uf q qp qd) short
  have windowEq (u : ℕ) (uf : u ∈ F) (v : ℕ) (vf : v ∈ V u) :
      ((banks u ∩ banks v).card:ℝ) =
        ((siftRows (Ioc ⌊z u v⌋₊ ⌊z u v+T^2/u/v⌋₊) (primesTo U)).card:ℝ) := by
    have vv := (mem_filter.mp vf).1
    have up := (us u uf).1
    have vp := (us v vv).1
    have cop := (ar u uf v vf).1
    have lc : u.lcm v=u*v := by
      have eq := Nat.gcd_mul_lcm u v
      change u.gcd v=1 at cop
      rw [cop,one_mul] at eq
      exact eq
    have inter : banks u ∩ banks v =
        (window s M).filter (fun b => h*(p*(u*v)) ∣ b ∧
          ∀ q ∈ primesTo U, ¬q ∣ b/h) := by
      ext b
      simp only [banks,mem_filter,mem_inter]
      rw [← lc,← Nat.lcm_mul_left,← Nat.lcm_mul_left,Nat.lcm_dvd_iff]
      tauto
    have free (q : ℕ) (hq : q ∈ primesTo U) : ¬q ∣ p*(u*v) := by
      have qp := (mem_filter.mp hq).2
      have qu : q ≤ U := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hq).1)
      intro d
      rcases qp.dvd_mul.mp d with dq|dq
      · have eq := (Nat.prime_dvd_prime_iff_eq qp pp).mp dq
        omega
      · rcases qp.dvd_mul.mp dq with dq|dq
        · exact (not_lt_of_ge qu) (rough u uf q qp dq)
        · exact (not_lt_of_ge qu) (rough v vv q qp dq)
    have dpos : 0 < p*(u*v) := Nat.mul_pos pp.pos (Nat.mul_pos up vp)
    have quo := anchor_exact_profile_quotient s M h (p*(u*v)) (primesTo U) hp dpos
      (fun q hq => (mem_filter.mp hq).2) free
    have len : T^2/u/v = (M:ℝ)/(h*(p*(u*v)):ℕ) := by
      rw [sqT]
      push_cast
      simp only [div_div,mul_assoc]
    rw [inter,quo]
    dsimp [z]
    rw [len,← add_div,← Nat.cast_add,Nat.floor_div_eq_div,Nat.floor_div_eq_div]
  have bd := slow_ordered_quotient_windows P F V T (U:ℝ) L r z
    (by exact_mod_cast hu) rp room pr us
    (fun u uf v vf => ⟨(mem_filter.mp vf).2.1,(us v (mem_filter.mp vf).1).2⟩)
    (fun u uf v vf => (ar u uf v vf).2.1)
    (by
      intro u uf v vf
      obtain ⟨D,ds,dc,de⟩ := fac v (mem_filter.mp vf).1
      have ne : D.Nonempty := by
        by_contra! empty
        have eq : D=∅ := not_nonempty_iff_eq_empty.mp empty
        have v1 : v=1 := by simpa [eq] using de.symm
        have big := (ar u uf v vf).2.1
        rw [v1,Nat.cast_one] at big
        have e := Real.exp_lt_exp.mpr (show 0 < L/13 by positivity)
        rw [Real.exp_zero] at e
        exact (not_lt_of_ge big) e
      exact ⟨D,ds,ne,dc,de⟩)
    (by intros; dsimp [z]; positivity)
    (fun u uf v vf => (ar u uf v vf).2.2)
  calc
    _ = ∑ u ∈ F, ∑ v ∈ V u,
        ((siftRows (Ioc ⌊z u v⌋₊ ⌊z u v+T^2/u/v⌋₊) (primesTo U)).card:ℝ) := by
      apply sum_congr rfl
      intro u uf
      exact sum_congr rfl (fun v vf => windowEq u uf v vf)
    _ ≤ _ := by simpa only [Nat.floor_natCast,K,reciprocalMass] using bd


/-- §6: actual first and full second moments, including the ordered
short intersections, for bounded significant-rank common-root banks. -/
theorem slow_low_rank_bank_moments :
    ∃ C : ℝ, 0 < C ∧ ∀ (s M h U p R : ℕ) (P F : Finset ℕ) (T L : ℝ),
      0 < h → p.Prime → U < p → 2 ≤ U → 20 ≤ Real.log (U:ℝ) →
      0 < R → 3 ≤ L/(26*(R:ℝ)) →
      T^2 = (M:ℝ)/(h*p:ℕ) → Real.exp (L/13)*(U:ℝ) ≤ T →
      (∀ q ∈ P, q.Prime ∧ U < q) →
      (∀ u ∈ F, 0 < u ∧ (u:ℝ) ≤ T) →
      (∀ u ∈ F, ∃ D : Finset ℕ, D ⊆ P ∧ D.card ≤ R ∧ D.prod id=u) →
      (∀ u ∈ F, Real.exp (4200*Real.log (U:ℝ)) ≤ (M:ℝ)/(h*(p*u):ℕ)) →
      let V := ∏ q ∈ primesTo U, (1-1/(q:ℝ))
      let S := T^2*V*∑ u ∈ F, 1/(u:ℝ)
      let banks := fun u : ℕ => (window s M).filter (fun b =>
        h*(p*u) ∣ b ∧ ∀ q ∈ primesTo U, ¬q ∣ b/h)
      let K := 14/(L/(26*(R:ℝ)))*Real.exp (reciprocalMass P)
      S/2 ≤ ∑ u ∈ F, ((banks u).card:ℝ) ∧
      (∑ u ∈ F, ∑ v ∈ F, ((banks u ∩ banks v).card:ℝ)) ≤
        (C*(2:ℝ)^R*Real.exp (reciprocalMass P)+
          288*K*(1+1/Real.log 2)/V)*S := by
  classical
  obtain ⟨C,cp,upper⟩ := selberg_short_window_mertens
  refine ⟨C,cp,?_⟩
  intro s M h U p R P F T L hp pp pu hu ul rp room sqT scale pr us fac singleLength V S banks K
  let D := fun u : ℕ => if uf : u ∈ F then (fac u uf).choose else ∅
  have spec (u : ℕ) (uf : u ∈ F) : D u ⊆ P ∧ (D u).card ≤ R ∧ (D u).prod id=u := by
    simpa only [D,dif_pos uf] using (fac u uf).choose_spec
  have inj : Set.InjOn D (↑F : Set ℕ) := by
    intro u uf v vf eq
    exact (spec u uf).2.2.symm.trans ((congrArg (fun E : Finset ℕ => E.prod id) eq).trans (spec v vf).2.2)
  have vn : 0 ≤ V := by
    apply prod_nonneg
    intro q hq
    have q2 : (2:ℝ) ≤ q := by exact_mod_cast (mem_filter.mp hq).2.two_le
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  have vp : 0 < V := by
    have m := prime_mertens_product_lower U hu
    change 1/Real.log (U:ℝ) ≤ _*V at m
    by_contra! hV
    have eq : V=0 := le_antisymm hV vn
    rw [eq,mul_zero] at m
    exact (not_le_of_gt (by positivity : 0 < 1/Real.log (U:ℝ))) m
  have rough (u : ℕ) (uf : u ∈ F) (q : ℕ) (qp : q.Prime) (qd : q ∣ u) : U < q := by
    have aux (E : Finset ℕ) (sub : E ⊆ P) (qd : q ∣ E.prod id) : U < q := by
      induction E using Finset.induction_on with
      | empty => exact False.elim (qp.not_dvd_one (by simpa using qd))
      | @insert a E ha ih =>
        rw [prod_insert ha] at qd
        rcases qp.dvd_mul.mp qd with qa|qe
        · have ap := pr a (sub (mem_insert_self _ _))
          have eq := (Nat.prime_dvd_prime_iff_eq qp ap.1).mp qa
          simpa only [eq] using ap.2
        · exact ih (fun a ha => sub (mem_insert_of_mem ha)) qe
    rw [← (spec u uf).2.2] at qd
    exact aux _ (spec u uf).1 qd
  have free (u : ℕ) (uq : ∀ q : ℕ, q.Prime → q ∣ u → U < q)
      (q : ℕ) (hq : q ∈ primesTo U) : ¬q ∣ p*u := by
    have qp := (mem_filter.mp hq).2
    have qu : q ≤ U := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hq).1)
    intro qd
    rcases qp.dvd_mul.mp qd with qd|qd
    · have eq := (Nat.prime_dvd_prime_iff_eq qp pp).mp qd
      omega
    · exact (not_lt_of_ge qu) (uq q qp qd)
  have quot (u : ℕ) (up : 0 < u) (uq : ∀ q : ℕ, q.Prime → q ∣ u → U < q) :
      (banks u).card = (siftRows
        (Ioc ⌊(s:ℝ)/(h*(p*u):ℕ)⌋₊
          ⌊(s:ℝ)/(h*(p*u):ℕ)+(M:ℝ)/(h*(p*u):ℕ)⌋₊) (primesTo U)).card := by
    have e := anchor_exact_profile_quotient s M h (p*u) (primesTo U) hp (Nat.mul_pos pp.pos up)
      (fun q hq => (mem_filter.mp hq).2) (free u uq)
    rw [Nat.floor_div_eq_div,← add_div,← Nat.cast_add,Nat.floor_div_eq_div]
    exact e
  have scaleEq (u : ℕ) : (M:ℝ)/(h*(p*u):ℕ) = T^2/u := by
    rw [sqT]
    push_cast
    simp only [div_div,mul_assoc]
  have first (u : ℕ) (uf : u ∈ F) :
      (1/2:ℝ)*(T^2*V/(u:ℝ)) ≤ (banks u).card := by
    have e := slow_sieve_fixed_lower U ((s:ℝ)/(h*(p*u):ℕ)) ((M:ℝ)/(h*(p*u):ℕ))
      hu ul (by positivity) (singleLength u uf)
    rw [← quot u (us u uf).1 (rough u uf),scaleEq] at e
    convert e using 1 <;> ring
  let H := fun u v : ℕ => T^2*(u.gcd v:ℝ)/u/v
  have symH (u v : ℕ) : H u v=H v u := by
    dsimp [H]
    rw [Nat.gcd_comm u v]
    ring
  have longPair (u v : ℕ) (uf : u ∈ F) (vf : v ∈ F) (long : (U:ℝ) ≤ H u v) :
      ((banks u∩banks v).card:ℝ) ≤ C*(T^2*V)/((u.lcm v:ℕ):ℝ) := by
    have up := (us u uf).1
    have vp' := (us v vf).1
    have lp : 0 < u.lcm v := by
      have eq := Nat.gcd_mul_lcm u v
      by_contra! no
      have zero : u.lcm v=0 := by omega
      rw [zero,mul_zero] at eq
      exact (Nat.ne_of_gt (Nat.mul_pos up vp')) eq.symm
    have lrough (q : ℕ) (qp : q.Prime) (qd : q ∣ u.lcm v) : U < q := by
      have dd : u.lcm v ∣ u*v := Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
      rcases qp.dvd_mul.mp (qd.trans dd) with qd|qd
      · exact rough u uf q qp qd
      · exact rough v vf q qp qd
    have inter : banks u ∩ banks v=banks (u.lcm v) := by
      ext b
      simp only [banks,mem_filter,mem_inter]
      rw [← Nat.lcm_mul_left,← Nat.lcm_mul_left,Nat.lcm_dvd_iff]
      tauto
    have len : H u v=T^2/(u.lcm v:ℕ) := by
      have eq : (u.gcd v:ℝ)*(u.lcm v:ℝ)=(u:ℝ)*(v:ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm u v
      have upR : (0:ℝ)<u := by exact_mod_cast up
      have vpR : (0:ℝ)<v := by exact_mod_cast vp'
      have lpR : (0:ℝ)<u.lcm v := by exact_mod_cast lp
      dsimp [H]
      field_simp [upR.ne',vpR.ne',lpR.ne']
      nlinarith only [congrArg (fun x : ℝ => T^2*x) eq]
    have e := upper ((s:ℝ)/(h*(p*(u.lcm v)):ℕ)) ((M:ℝ)/(h*(p*(u.lcm v)):ℕ))
      U (by positivity) (by exact_mod_cast hu) (by rw [scaleEq,← len]; exact long)
    rw [Nat.floor_natCast,← quot _ lp lrough] at e
    rw [inter]
    refine e.trans_eq ?_
    rw [scaleEq]
    ring
  have longRow (u : ℕ) (uf : u ∈ F) :
      (∑ v ∈ F.filter (fun v => (U:ℝ) ≤ H u v), ((banks u∩banks v).card:ℝ)) ≤
        C*(2:ℝ)^R*Real.exp (reciprocalMass P)*(T^2*V/(u:ℝ)) := by
    have ar := anchor_reciprocal_lcm_sum P (D u) (F.image D) (fun q hq => (pr q hq).1)
      (spec u uf).1 (by intro E he; obtain ⟨v,hv,rfl⟩ := mem_image.mp he; exact (spec v hv).1)
    rw [sum_image inj,(spec u uf).2.2] at ar
    have ar' : (∑ v ∈ F, 1/((u.lcm v:ℕ):ℝ)) ≤
        (2:ℝ)^R*Real.exp (reciprocalMass P)/(u:ℝ) := by
      have eq : (∑ v ∈ F, 1/((u.lcm ((D v).prod id):ℕ):ℝ)) =
          ∑ v ∈ F, 1/((u.lcm v:ℕ):ℝ) := by
        exact sum_congr rfl fun v vf => by rw [(spec v vf).2.2]
      rw [eq] at ar
      refine ar.trans ?_
      gcongr <;> first | exact (spec u uf).2.1 | (simp [reciprocalMass, one_div]; done) | (norm_num; done)
    calc
      _ ≤ ∑ v ∈ F.filter (fun v => (U:ℝ) ≤ H u v),
          C*(T^2*V)/((u.lcm v:ℕ):ℝ) := by
        exact sum_le_sum fun v hv => longPair u v uf (mem_filter.mp hv).1 (mem_filter.mp hv).2
      _ ≤ ∑ v ∈ F, C*(T^2*V)/((u.lcm v:ℕ):ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ _ := by
        simp only [div_eq_mul_inv,← mul_sum,one_mul] at ar' ⊢
        convert mul_le_mul_of_nonneg_left ar' (by positivity : 0 ≤ C*(T^2*V)) using 1 <;> ring
  let short := fun u v : ℕ => if H u v < U then ((banks u∩banks v).card:ℝ) else 0
  let ordered := fun u v : ℕ => if u ≤ v then short u v else 0
  have symShort (u v : ℕ) : short u v=short v u := by
    simp only [short,symH u v,inter_comm (banks u) (banks v)]
  have splitShort (u v : ℕ) : short u v ≤ ordered u v+ordered v u := by
    have nn : 0 ≤ short u v := by dsimp [short]; split_ifs <;> positivity
    rcases le_total u v with uv|vu
    · simp only [ordered,if_pos uv]
      exact le_add_of_nonneg_right (by split_ifs <;> first | exact le_rfl | exact (symShort u v) ▸ nn)
    · simp only [ordered,if_pos vu,← symShort u v]
      exact le_add_of_nonneg_left (by split_ifs <;> first | exact le_rfl | exact nn)
  have ord := slow_actual_ordered_short_banks s M h U p P F T L (R:ℝ) hp pp pu hu
    (by exact_mod_cast rp) room sqT scale (fun q hq => (pr q hq).1) us rough
    (by intro u uf; obtain ⟨E,es,er,eq⟩ := fac u uf; exact ⟨E,es,by exact_mod_cast er,eq⟩)
  have ord' : (∑ u ∈ F, ∑ v ∈ F, ordered u v) ≤
      (∑ u ∈ F, 144*(T^2/u))*(K*(1+1/Real.log 2)) := by
    simpa only [ordered,short,H,K,sum_filter,ite_and] using ord
  have shortBound : (∑ u ∈ F, ∑ v ∈ F, short u v) ≤
      2*((∑ u ∈ F, 144*(T^2/u))*(K*(1+1/Real.log 2))) := by
    have bd := sum_le_sum (fun u (_ : u ∈ F) =>
      sum_le_sum (fun v (_ : v ∈ F) => splitShort u v))
    simp only [sum_add_distrib] at bd
    rw [sum_comm (s := F) (t := F) (f := fun u v => ordered v u)] at bd
    linarith only [bd,ord']
  constructor
  · have e := sum_le_sum first
    dsimp [S]
    rw [show (T^2*V*∑ u∈F,1/(u:ℝ))/2 =
        ∑ u∈F,(1/2:ℝ)*(T^2*V/(u:ℝ)) by
      rw [mul_sum]; simp only [div_eq_mul_inv,one_mul,← sum_mul,← mul_sum]; ring]
    exact e
  · have sumSplit : (∑ u ∈ F, ∑ v ∈ F, ((banks u∩banks v).card:ℝ)) =
        (∑ u ∈ F, ∑ v ∈ F.filter (fun v => (U:ℝ) ≤ H u v), ((banks u∩banks v).card:ℝ))+
        (∑ u ∈ F, ∑ v ∈ F, short u v) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro u _
      rw [sum_filter,← sum_add_distrib]
      apply sum_congr rfl
      intro v _
      dsimp [short]
      by_cases hh : (U:ℝ) ≤ H u v
      · simp [hh,not_lt.mpr hh]
      · simp [hh,lt_of_not_ge hh]
    have longBound := sum_le_sum longRow
    rw [sumSplit]
    refine (add_le_add longBound shortBound).trans_eq ?_
    dsimp [S]
    simp only [div_eq_mul_inv,one_mul,← sum_mul,← mul_sum]
    field_simp [vp.ne'] <;> ring


/-- §6: combine the actual cofactor count with both intersection moments
and Cauchy, with the explicit remaining parameter ratio η. -/
theorem slow_low_rank_actual_expansion :
    ∃ C : ℝ, 0 < C ∧ ∀ (s M h U p R r B Z : ℕ)
      (P Q F A : Finset ℕ) (rows : ℕ → Finset ℕ) (T L β : ℝ),
      0 < h → p.Prime → U < p → 2 ≤ U → 20 ≤ Real.log (U:ℝ) →
      0 < R → 3 ≤ L/(26*(R:ℝ)) →
      T^2 = (M:ℝ)/(h*p:ℕ) → Real.exp (L/13)*(U:ℝ) ≤ T →
      (∀ q ∈ P, q.Prime ∧ U < q) → (∀ q ∈ Q, q.Prime) →
      (∀ u ∈ F, 0 < u ∧ (u:ℝ) ≤ T) →
      (∀ u ∈ F, ∃ D : Finset ℕ, D ⊆ P ∧ D.card ≤ R ∧ D.prod id=u) →
      (∀ u ∈ F, Real.exp (4200*Real.log (U:ℝ)) ≤ (M:ℝ)/(h*(p*u):ℕ)) →
      1 < Z → Z^r ≤ B → 0 < β →
      (∀ u ∈ F, (B:ℝ) ≤ β*((M:ℝ)/(h*(p*u):ℕ))) →
      A ⊆ F.biUnion rows →
      (∀ u ∈ F, rows u ⊆ window 0 M) →
      (∀ u ∈ F, ∀ a ∈ rows u, h*(p*u) ∣ a ∧ ∃ D : Finset ℕ,
        D ⊆ Q ∧ D.card ≤ r ∧ D.prod id = a/(h*(p*u))) →
      let V := ∏ q ∈ primesTo U, (1-1/(q:ℝ))
      let K := 14/(L/(26*(R:ℝ)))*Real.exp (reciprocalMass P)
      let J := C*(2:ℝ)^R*Real.exp (reciprocalMass P)+288*K*(1+1/Real.log 2)/V
      let η := (β+(1+reciprocalMass Q)^r*Real.log 4/Real.log Z*Real.exp 1)/V
      let banks := fun u : ℕ => (window s M).filter (fun b =>
        h*(p*u) ∣ b ∧ ∀ q ∈ primesTo U, ¬q ∣ b/h)
      (A.card:ℝ)/(4*J*η) ≤ ((F.biUnion banks).card:ℝ) := by
  classical
  obtain ⟨C,cp,mom⟩ := slow_low_rank_bank_moments
  refine ⟨C,cp,?_⟩
  intro s M h U p R r B Z P Q F A rows T L β hp pp pu hu ul rp room sqT scale
    pr qr us fac lengths zp cut bp cutoff cover src assigned V K J η banks
  let S := T^2*V*∑ u ∈ F, 1/(u:ℝ)
  let W := (1+reciprocalMass Q)^r*Real.log 4/Real.log Z*Real.exp 1
  have vp : 0 < V := by
    apply prod_pos
    intro q hq
    have q2 : (2:ℝ) ≤ q := by exact_mod_cast (mem_filter.mp hq).2.two_le
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have mn : 0 ≤ reciprocalMass Q := sum_nonneg fun _ _ => by positivity
  have wp : 0 < W := by
    dsimp [W]
    have lz : 0 < Real.log (Z:ℝ) := Real.log_pos (by exact_mod_cast zp)
    positivity
  have kp : 0 < K := by
    have t : 0 < L/(26*(R:ℝ)) := by linarith
    dsimp [K]
    positivity
  have jp : 0 < J := by dsimp [J]; positivity
  have ep : 0 < η := by change 0 < (β+W)/V; positivity
  have sn : 0 ≤ S := mul_nonneg (mul_nonneg (sq_nonneg T) vp.le)
    (sum_nonneg fun _ _ => by positivity)
  have size (u : ℕ) (uf : u ∈ F) :
      ((rows u).card:ℝ) ≤ η*(T^2*V/(u:ℝ)) := by
    have dpos := Nat.mul_pos pp.pos (us u uf).1
    have hp' : (0:ℝ) < (h*(p*u):ℕ) := by exact_mod_cast Nat.mul_pos hp dpos
    have bd := slow_actual_low_rank_cofactor_count (rows u) Q M h (p*u) B Z r
      hp dpos zp cut qr (src u uf) (assigned u uf)
    have fl : ((M/(h*(p*u)):ℕ):ℝ) ≤ (M:ℝ)/(h*(p*u):ℕ) := by
      apply (le_div_iff₀ hp').mpr
      exact_mod_cast Nat.div_mul_le_self M (h*(p*u))
    have len : (M:ℝ)/(h*(p*u):ℕ) = T^2/u := by
      rw [sqT]
      push_cast
      simp only [div_div,mul_assoc]
    have bd' : ((rows u).card:ℝ) ≤ (B:ℝ)+W*((M/(h*(p*u)):ℕ):ℝ) := by
      convert bd using 1 <;> dsimp [W] <;> ring
    calc
      _ ≤ (B:ℝ)+W*((M/(h*(p*u)):ℕ):ℝ) := bd'
      _ ≤ β*((M:ℝ)/(h*(p*u):ℕ))+W*((M:ℝ)/(h*(p*u):ℕ)) :=
        add_le_add (cutoff u uf) (mul_le_mul_of_nonneg_left fl wp.le)
      _ = _ := by
        rw [len]
        change β*(T^2/u)+W*(T^2/u) = (β+W)/V*(T^2*V/u)
        have upR : (0 : ℝ) < u := by exact_mod_cast (us u uf).1
        field_simp [vp.ne', upR.ne'] <;> ring
  have total : (A.card:ℝ) ≤ η*S := by
    have ca : (A.card:ℝ) ≤ ∑ u ∈ F, ((rows u).card:ℝ) := by
      exact_mod_cast (card_le_card cover).trans (Finset.card_biUnion_le (s := F) (t := rows))
    refine ca.trans ((sum_le_sum size).trans_eq ?_)
    dsimp [S]
    simp only [div_eq_mul_inv,one_mul,mul_sum,mul_assoc]
  have mm : S/2 ≤ ∑ u ∈ F, ((banks u).card:ℝ) ∧
      (∑ u ∈ F, ∑ v ∈ F, ((banks u∩banks v).card:ℝ)) ≤ J*S := by
    exact mom s M h U p R P F T L hp pp pu hu ul rp room sqT scale pr us fac lengths
  by_cases zero : S=0
  · have az : (A.card:ℝ)=0 := by
      rw [zero,mul_zero] at total
      exact le_antisymm total (Nat.cast_nonneg _)
    rw [az,zero_div]
    positivity
  · have pos := lt_of_le_of_ne sn (Ne.symm zero)
    have expand := adaptive_family_support_bound F banks S (1/2) J pos
      (by norm_num) jp (by simpa only [div_eq_mul_inv,mul_comm,one_mul] using mm.1) mm.2
    refine le_trans ?_ expand
    apply (le_div_iff₀ jp).mpr
    have eq : (A.card:ℝ)/(4*J*η)*J=(A.card:ℝ)/(4*η) := by
      field_simp [jp.ne',ep.ne'] <;> ring
    rw [eq]
    apply (div_le_iff₀ (by positivity : 0 < 4*η)).mpr
    convert total using 1 <;> ring


/-- §6: aggregate the actual ordered low-rank expansions over distinct
profile-root pairs, charging the target hinge only once per root. -/
theorem slow_low_rank_actual_payment :
    ∃ C : ℝ, 0 < C ∧ ∀ (s M U R r B Z : ℕ)
      (P Q I : Finset ℕ) (G : Finset (ℕ×ℕ))
      (F A : ℕ×ℕ → Finset ℕ) (rows : ℕ×ℕ → ℕ → Finset ℕ)
      (T : ℕ×ℕ → ℝ) (L β σ θ : ℝ)
      (profile : ℕ → ℕ) (active : ℕ → Finset ℕ) (z Y : ℕ → ℝ),
      2 ≤ U → 20 ≤ Real.log (U:ℝ) →
      0 < R → 3 ≤ L/(26*(R:ℝ)) →
      (∀ q ∈ P, q.Prime ∧ U < q) → (∀ q ∈ Q, q.Prime) →
      1 < Z → Z^r ≤ B → 0 < β → 0 < σ → 0 < θ →
      (∀ e ∈ G, 0 < e.1 ∧ e.2.Prime ∧ U < e.2 ∧ θ ≤ z e.2 ∧
        (T e)^2 = (M:ℝ)/(e.1*e.2:ℕ) ∧
        Real.exp (L/13)*(U:ℝ) ≤ T e) →
      (∀ e ∈ G, ∀ u ∈ F e, 0 < u ∧ (u:ℝ) ≤ T e) →
      (∀ e ∈ G, ∀ u ∈ F e, ∃ D : Finset ℕ,
        D ⊆ P ∧ D.card ≤ R ∧ D.prod id=u) →
      (∀ e ∈ G, ∀ u ∈ F e,
        Real.exp (4200*Real.log (U:ℝ)) ≤ (M:ℝ)/(e.1*(e.2*u):ℕ)) →
      (∀ e ∈ G, ∀ u ∈ F e, (B:ℝ) ≤ β*((M:ℝ)/(e.1*(e.2*u):ℕ))) →
      (∀ e ∈ G, A e ⊆ (F e).biUnion (rows e)) →
      (∀ e ∈ G, ∀ u ∈ F e, rows e u ⊆ window 0 M) →
      (∀ e ∈ G, ∀ u ∈ F e, ∀ a ∈ rows e u, e.1*(e.2*u) ∣ a ∧
        ∃ D : Finset ℕ, D ⊆ Q ∧ D.card ≤ r ∧ D.prod id = a/(e.1*(e.2*u))) →
      (∀ q, 0 ≤ z q) →
      (∀ b ∈ I, (active b).sum z ≤ Y b) →
      (∀ e ∈ G, ∀ u ∈ F e, ∀ b ∈ window s M,
        e.1*(e.2*u) ∣ b → (∀ q ∈ primesTo U, ¬q ∣ b/e.1) →
        b ∈ I ∧ profile b=e.1 ∧ e.2 ∈ active b ∧ 1+σ ≤ Y b) →
      let V := ∏ q ∈ primesTo U, (1-1/(q:ℝ))
      let K := 14/(L/(26*(R:ℝ)))*Real.exp (reciprocalMass P)
      let J := C*(2:ℝ)^R*Real.exp (reciprocalMass P)+288*K*(1+1/Real.log 2)/V
      let η := (β+(1+reciprocalMass Q)^r*Real.log 4/Real.log Z*Real.exp 1)/V
      (σ/(1+σ))*(1/(4*J*η))*θ*(∑ e ∈ G, ((A e).card:ℝ)) ≤
        ∑ b ∈ I, max (Y b-1) 0 := by
  classical
  obtain ⟨C,cp,expand⟩ := slow_low_rank_actual_expansion
  refine ⟨C,cp,?_⟩
  intro s M U R r B Z P Q I G F A rows T L β σ θ profile active z Y
    hu ul rp room pr qr zp cut bp sp tp groups us fac lengths cutoff cover src assigned zn load bank
    V K J η
  let banks := fun (e : ℕ×ℕ) (u : ℕ) => (window s M).filter (fun b =>
    e.1*(e.2*u) ∣ b ∧ ∀ q ∈ primesTo U, ¬q ∣ b/e.1)
  let Cbank := fun e => (F e).biUnion (banks e)
  have vp : 0 < V := by
    apply prod_pos
    intro q hq
    have q2 : (2:ℝ) ≤ q := by exact_mod_cast (mem_filter.mp hq).2.two_le
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have kp : 0 < K := by
    have t : 0 < L/(26*(R:ℝ)) := by linarith
    dsimp [K]
    positivity
  have jp : 0 < J := by dsimp [J]; positivity
  have ep : 0 < η := by
    have mn : 0 ≤ reciprocalMass Q := sum_nonneg fun _ _ => by positivity
    have lz : 0 < Real.log (Z:ℝ) := Real.log_pos (by exact_mod_cast zp)
    dsimp [η]
    positivity
  have expansion (e : ℕ×ℕ) (he : e ∈ G) :
      (1/(4*J*η))*((A e).card:ℝ) ≤ ((Cbank e).card:ℝ) := by
    obtain ⟨hp,pp,pu,_,sqT,scale⟩ := groups e he
    have ex := expand s M e.1 U e.2 R r B Z P Q (F e) (A e) (rows e) (T e) L β
      hp pp pu hu ul rp room sqT scale pr qr (us e he) (fac e he)
      (lengths e he) zp cut bp (cutoff e he) (cover e he) (src e he) (assigned e he)
    calc
      _ = ((A e).card:ℝ)/(4*J*η) := by ring
      _ ≤ _ := ex
  have info (e : ℕ×ℕ) (he : e ∈ G) (b : ℕ) (hb : b ∈ Cbank e) :
      b ∈ I ∧ profile b=e.1 ∧ e.2 ∈ active b ∧ 1+σ ≤ Y b := by
    obtain ⟨u,hu',hb⟩ := mem_biUnion.mp hb
    obtain ⟨hw,hd,hq⟩ := mem_filter.mp hb
    exact bank e he u hu' b hw hd hq
  have paid := anchor_rooted_family_payment G I Cbank A profile active z Y σ
    (1/(4*J*η)) sp (by positivity) zn
    (fun e he b hb => (info e he b hb).1)
    (fun e he b hb => (info e he b hb).2) load expansion
  have weight : θ*(∑ e ∈ G, ((A e).card:ℝ)) ≤
      ∑ e ∈ G, z e.2*((A e).card:ℝ) := by
    rw [mul_sum]
    exact sum_le_sum fun e he =>
      mul_le_mul_of_nonneg_right (groups e he).2.2.2.1 (Nat.cast_nonneg _)
  calc
    _ = (σ/(1+σ)*(1/(4*J*η)))*(θ*(∑ e ∈ G, ((A e).card:ℝ))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left weight (by positivity)).trans paid

/-- §6: decreasing-size atom balancing gives a saturated anchor satisfying
both the rooted-square and cubic size constraints, including singleton escape. -/
theorem slow_bounded_anchor_selection (S : Finset ℕ) (z : ℕ → ℝ)
    (N : ℕ) (s σ : ℝ)
    (pos : ∀ p ∈ S, 0 < p) (price : ∀ p ∈ S, z p ≤ 1)
    (size : S.prod id ≤ N) (sn : 0 ≤ s) (su : s < 1) (sp : 0 < σ)
    (over : 2+2*σ < s+S.sum z) :
    ∃ D ⊆ S, ∃ p ∈ D, 1+σ < s+D.sum z ∧
      (D.prod id)^2 ≤ N*p ∧ (D.prod id)^3 ≤ N^2 := by
  classical
  obtain ⟨G,T,dis,un,gb,tb⟩ := atom_partition id S pos
  have gs : G ⊆ S := un ▸ subset_union_left
  have ts : T ⊆ S := un ▸ subset_union_right
  have gbound (p : ℕ) (hp : p ∈ G) : (G.prod id)^2 ≤ N*p :=
    (gb p hp).trans (Nat.mul_le_mul_right p size)
  have tbound (p : ℕ) (hp : p ∈ T) : (T.prod id)^2 ≤ N*p :=
    (tb p hp).trans (Nat.mul_le_mul_right p size)
  have split : G.sum z+T.sum z = S.sum z := by rw [← sum_union dis,un]
  have np : 0 < N := (prod_pos pos).trans_le size
  have smallLoad (D : Finset ℕ) (ds : D ⊆ S)
      (bound : ∀ p ∈ D, (D.prod id)^2 ≤ N*p)
      (bad : ¬ (D.prod id)^3 ≤ N^2) : D.sum z ≤ 1 := by
    have hc : D.card ≤ 1 := by
      by_contra! h
      exact bad (mixed_atom_cube id D N (fun p hp => pos p (ds hp)) (by omega) bound)
    calc
      _ ≤ ∑ _p ∈ D, (1:ℝ) := sum_le_sum (fun p hp => price p (ds hp))
      _ = (D.card:ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hc
  have oneCube (bad : ¬ (G.prod id)^3 ≤ N^2) : (T.prod id)^3 ≤ N^2 := by
    by_contra! tbad
    have gbad : N^2 < (G.prod id)^3 := lt_of_not_ge bad
    have large : N^2*N^2 < (G.prod id)^3*(T.prod id)^3 :=
      (mul_lt_mul_of_pos_right gbad (pow_pos np 2)).trans_le
        (Nat.mul_le_mul_left _ tbad.le)
    have prodle : G.prod id*T.prod id ≤ N := by rw [← prod_union dis,un]; exact size
    have small : (G.prod id)^3*(T.prod id)^3 ≤ N^2*N^2 := by
      calc
        _ = (G.prod id*T.prod id)^3 := by ring
        _ ≤ N^3 := pow_le_pow_left₀ (Nat.zero_le _) prodle 3
        _ ≤ N^4 := Nat.pow_le_pow_right np (by norm_num)
        _ = _ := by ring
    exact (not_lt_of_ge small) large
  have chooseD (D : Finset ℕ) (ds : D ⊆ S)
      (bound : ∀ p ∈ D, (D.prod id)^2 ≤ N*p)
      (cube : (D.prod id)^3 ≤ N^2) (sat : 1+σ < s+D.sum z) :
      ∃ D ⊆ S, ∃ p ∈ D, 1+σ < s+D.sum z ∧
        (D.prod id)^2 ≤ N*p ∧ (D.prod id)^3 ≤ N^2 := by
    have dne : D.Nonempty := by
      rcases D.eq_empty_or_nonempty with h|h
      · rw [h,sum_empty] at sat
        linarith
      · exact h
    obtain ⟨p,hp⟩ := dne
    exact ⟨D,ds,p,hp,sat,bound p hp,cube⟩
  by_cases gc : (G.prod id)^3 ≤ N^2
  · by_cases gsat : 1+σ < s+G.sum z
    · exact chooseD G gs gbound gc gsat
    · have tc : (T.prod id)^3 ≤ N^2 := by
        by_contra! h
        have tl := smallLoad T ts tbound (not_le.mpr h)
        linarith only [gsat,tl,over,split,sp]
      exact chooseD T ts tbound tc (by linarith only [gsat,split,over,sn])
  · have gl := smallLoad G gs gbound gc
    exact chooseD T ts tbound (oneCube gc) (by linarith only [gl,split,over,sp])

/-- §6: choose a bounded saturated anchor on the actual source row and recover the exact squarefree cofactor. -/
theorem slow_low_rank_source_anchor
    (P Q : Finset ℕ) (M a h R r : ℕ) (z : ℕ → ℝ) (s σ : ℝ)
    (hp : 0 < h) (hd : h ∣ a) (aw : a ∈ window 0 M)
    (pq : P ⊆ Q) (pr : ∀ p ∈ Q, p.Prime)
    (price : ∀ p ∈ P, z p ≤ 1) (sn : 0 ≤ s) (su : s < 1) (sp : 0 < σ)
    (whole : (Q.filter (· ∣ a/h)).prod id = a/h)
    (rank : (Q.filter (· ∣ a/h)).card ≤ r)
    (sigRank : (P.filter (· ∣ a/h)).card ≤ R)
    (over : 2+2*σ < s+(P.filter (· ∣ a/h)).sum z) :
    ∃ D ⊆ P.filter (· ∣ a/h), ∃ p ∈ D,
      1+σ < s+D.sum z ∧ D.card ≤ R ∧
      (D.prod id)^2 ≤ (M/h)*p ∧ (D.prod id)^3 ≤ (M/h)^2 ∧
      h*D.prod id ∣ a ∧
      ∃ E ⊆ Q, E.card ≤ r ∧ E.prod id = a/(h*D.prod id) := by
  classical
  let S := P.filter (· ∣ a/h)
  let W := Q.filter (· ∣ a/h)
  have sw : S ⊆ W := by
    intro q hq
    exact mem_filter.mpr ⟨pq (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩
  have sp' (q : ℕ) (hq : q ∈ S) : 0 < q := (pr q (pq (mem_filter.mp hq).1)).pos
  have wp (q : ℕ) (hq : q ∈ W) : 0 < q := (pr q (mem_filter.mp hq).1).pos
  have ab : 0 < a ∧ a ≤ M := by simpa [window] using aw
  have size : S.prod id ≤ M/h := by
    calc
      _ ≤ W.prod id := Nat.le_of_dvd (prod_pos wp)
        (prod_dvd_prod_of_subset S W id sw)
      _ = a/h := whole
      _ ≤ M/h := Nat.div_le_div_right ab.2
  obtain ⟨D,ds,p,pd,sat,sq,cube⟩ := slow_bounded_anchor_selection S z (M/h) s σ
    sp' (fun q hq => price q (mem_filter.mp hq).1) size sn su sp over
  have dw : D ⊆ W := ds.trans sw
  let E := W \ D
  have eqprod : E.prod id * D.prod id = a/h := by
    exact (prod_sdiff dw).trans whole
  have eq : a = E.prod id*(h*D.prod id) := by
    calc
      a = (a/h)*h := (Nat.div_mul_cancel hd).symm
      _ = _ := by rw [← eqprod]; ring
  have div : h*D.prod id ∣ a := by
    refine ⟨E.prod id,?_⟩
    rw [eq,mul_comm]
  have dp : 0 < D.prod id := prod_pos fun q hq => sp' q (ds hq)
  have cofactor : E.prod id = a/(h*D.prod id) := by
    rw [eq,Nat.mul_div_cancel _ (Nat.mul_pos hp dp)]
  exact ⟨D,ds,p,pd,sat,(card_le_card ds).trans sigRank,sq,cube,div,
    E,(sdiff_subset : E ⊆ W).trans (filter_subset _ _),
    (card_le_card (sdiff_subset : E ⊆ W)).trans rank,cofactor⟩

set_option maxHeartbeats 3000000 in
/-- §6 (9): choose the actual saturated bounded anchors, form the exact
cofactor fibres, instantiate the ordered banks, and pay the actual low-rank source count. -/
theorem slow_actual_low_rank_source_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (s M U R r : ℕ) (x σ θ : ℝ)
      (P Q A : Finset ℕ) (z core : ℕ → ℝ) (profile : ℕ → ℕ),
      1 < M → 2 ≤ U → 20 ≤ Real.log (U:ℝ) →
      31 ≤ x → (U:ℝ) ≤ Real.exp (Real.log (M:ℝ)/(Real.exp x)^3) →
      0 < R → 0 < r → 3 ≤ Real.log (M:ℝ)/(26*(R:ℝ)) →
      2 ≤ Real.log (M:ℝ)/(12*(r:ℝ)) → 0 < σ → 0 < θ →
      P ⊆ Q → (∀ q ∈ Q, q.Prime) → (∀ q ∈ P, U < q) →
      (∀ q ∈ P, θ ≤ z q ∧ z q ≤ 1) →
      (∀ q, 0 ≤ z q) → (∀ h, 0 ≤ core h) →
      (∀ v, 0 < v → 0 < profile v ∧ profile v ∣ v ∧
        (∀ p : ℕ, p.Prime → p ∣ profile v → p ∈ primesTo U) ∧
        (∀ p ∈ primesTo U, ¬p ∣ v/profile v)) →
      A ⊆ window 0 M →
      (∀ a ∈ A, (profile a)^2 ≤ M ∧ core (profile a) < 1 ∧
        (Q.filter (· ∣ a/profile a)).prod id = a/profile a ∧
        (Q.filter (· ∣ a/profile a)).card ≤ r ∧
        (P.filter (· ∣ a/profile a)).card ≤ R ∧
        2+2*σ < core (profile a)+(P.filter (· ∣ a/profile a)).sum z) →
      let L := Real.log (M:ℝ)
      let Z := ⌊Real.exp (L/(12*(r:ℝ)))⌋₊
      let V := ∏ q ∈ primesTo U, (1-1/(q:ℝ))
      let K := 14/(L/(26*(R:ℝ)))*Real.exp (reciprocalMass P)
      let J := C*(2:ℝ)^R*Real.exp (reciprocalMass P)+288*K*(1+1/Real.log 2)/V
      let η := (Real.exp (-L/12)+(1+reciprocalMass Q)^r*Real.log 4/Real.log Z*Real.exp 1)/V
      let I := (window s M).filter (fun b => core (profile b) < 1)
      let Y := fun b => core (profile b)+(P.filter (· ∣ b)).sum z
      (σ/(1+σ))*(1/(4*J*η))*θ*(A.card:ℝ) ≤
        ∑ b ∈ I, max (Y b-1) 0 := by
  classical
  obtain ⟨C,cp,pay⟩ := slow_low_rank_actual_payment
  refine ⟨C,cp,?_⟩
  intro s M U R r x σ θ P Q A z core profile mp hu ul x31 upper rp rr room roomr sp tp
    pq qr pu price zn cn prof src bad L Z V K J η I Y
  let B := ⌊Real.exp (L/12)⌋₊
  let β := Real.exp (-L/12)
  have cutData := slow_low_rank_integer_cutoffs L (Real.exp (L/6)) r rr roomr le_rfl
  change 1 < Z ∧ Z^r ≤ B ∧ _ ∧ _ at cutData
  have pos (a : ℕ) (ha : a ∈ A) : 0 < a := (mem_Ioc.mp (src ha)).1
  have witness (a : ℕ) (ha : a ∈ A) :
      ∃ D ⊆ P.filter (· ∣ a/profile a), ∃ p ∈ D,
        1+σ < core (profile a)+D.sum z ∧ D.card ≤ R ∧
        (D.prod id)^2 ≤ (M/profile a)*p ∧
        (D.prod id)^3 ≤ (M/profile a)^2 ∧
        profile a*D.prod id ∣ a ∧
        ∃ E ⊆ Q, E.card ≤ r ∧ E.prod id = a/(profile a*D.prod id) := by
    obtain ⟨hs,su,whole,rank,sigRank,over⟩ := bad a ha
    exact slow_low_rank_source_anchor P Q M a (profile a) R r z (core (profile a)) σ
      (prof a (pos a ha)).1 (prof a (pos a ha)).2.1 (src ha) pq qr
      (fun p hp => (price p hp).2) (cn _) su sp whole rank sigRank over
  let anchor := fun a : ℕ => if ha : a ∈ A then Classical.choose (witness a ha) else ∅
  let root := fun a : ℕ => if ha : a ∈ A then
    Classical.choose (Classical.choose_spec (witness a ha)).2 else 0
  have data (a : ℕ) (ha : a ∈ A) :
      anchor a ⊆ P.filter (· ∣ a/profile a) ∧ root a ∈ anchor a ∧
      1+σ < core (profile a)+(anchor a).sum z ∧ (anchor a).card ≤ R ∧
      ((anchor a).prod id)^2 ≤ (M/profile a)*root a ∧
      ((anchor a).prod id)^3 ≤ (M/profile a)^2 ∧
      profile a*(anchor a).prod id ∣ a ∧
      ∃ E ⊆ Q, E.card ≤ r ∧ E.prod id = a/(profile a*(anchor a).prod id) := by
    have d := Classical.choose_spec (witness a ha)
    have e := Classical.choose_spec d.2
    simp only [anchor,root,dif_pos ha]
    exact ⟨d.1,e⟩
  let tail := fun a => (anchor a).erase (root a)
  let u := fun a => (tail a).prod id
  let key := fun a => (profile a,root a)
  let T := fun e : ℕ×ℕ => Real.sqrt ((M:ℝ)/(e.1*e.2:ℕ))
  have asub (a : ℕ) (ha : a ∈ A) : anchor a ⊆ P :=
    (data a ha).1.trans (filter_subset _ _)
  have rp' (a : ℕ) (ha : a ∈ A) : root a ∈ P :=
    asub a ha (data a ha).2.1
  have prodEq (a : ℕ) (ha : a ∈ A) :
      (anchor a).prod id = root a*u a := by
    have e := prod_erase_mul (anchor a) id (data a ha).2.1
    change (anchor a).prod id = root a*((anchor a).erase (root a)).prod id
    rw [mul_comm]
    exact e.symm
  have upos (a : ℕ) (ha : a ∈ A) : 0 < u a :=
    prod_pos fun p hp => (qr p (pq (asub a ha (mem_of_mem_erase hp)))).pos
  have tsq (a : ℕ) (ha : a ∈ A) : (T (key a))^2 = (M:ℝ)/(profile a*root a:ℕ) := by
    dsimp [T,key]
    exact Real.sq_sqrt (by positivity)
  have tpos (a : ℕ) (ha : a ∈ A) : 0 < T (key a) := by
    dsimp [T,key]
    apply Real.sqrt_pos.2
    have hp : (0:ℝ) < profile a := by exact_mod_cast (prof a (pos a ha)).1
    have pr : (0:ℝ) < root a := by exact_mod_cast (qr _ (pq (rp' a ha))).pos
    have mr : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    exact div_pos mr (by exact_mod_cast Nat.mul_pos (prof a (pos a ha)).1
      (qr _ (pq (rp' a ha))).pos)
  have geom (a : ℕ) (ha : a ∈ A) :
      (u a:ℝ) ≤ T (key a) ∧
      Real.exp (L/13)*(U:ℝ) ≤ T (key a) ∧
      Real.exp (4200*Real.log (U:ℝ)) ≤ (M:ℝ)/(profile a*(root a*u a):ℕ) ∧
      Real.exp (L/6) ≤ (M:ℝ)/(profile a*(root a*u a):ℕ) := by
    obtain ⟨ds,pd,sat,dc,sq,cube,div,cof⟩ := data a ha
    have hp := (prof a (pos a ha)).1
    have pr := (qr _ (pq (rp' a ha))).pos
    have dp : 0 < (anchor a).prod id := prod_pos fun q hq => (qr q (pq (asub a ha hq))).pos
    have pd' : root a ≤ (anchor a).prod id := Nat.le_of_dvd dp (dvd_prod_of_mem id pd)
    have hr : (0:ℝ) < profile a := by exact_mod_cast hp
    have prR : (0:ℝ) < root a := by exact_mod_cast pr
    have ur : (0:ℝ) < u a := by exact_mod_cast upos a ha
    have nl : ((M/profile a:ℕ):ℝ) ≤ (M:ℝ)/profile a := by
      apply (le_div_iff₀ hr).mpr
      exact_mod_cast Nat.div_mul_le_self M (profile a)
    have cub : (((anchor a).prod id:ℕ):ℝ)^3 ≤ ((M:ℝ)/profile a)^2 := by
      have h : (((anchor a).prod id:ℕ):ℝ)^3 ≤ ((M/profile a:ℕ):ℝ)^2 := by exact_mod_cast cube
      exact h.trans (pow_le_pow_left₀ (by positivity) nl 2)
    have sq' : (((anchor a).prod id:ℕ):ℝ)^2 ≤ ((M:ℝ)/profile a)*(root a:ℝ) := by
      have h : (((anchor a).prod id:ℕ):ℝ)^2 ≤ ((M/profile a:ℕ):ℝ)*(root a:ℝ) := by exact_mod_cast sq
      exact h.trans (mul_le_mul_of_nonneg_right nl prR.le)
    have eqR : (((anchor a).prod id:ℕ):ℝ) = (root a:ℝ)*(u a:ℝ) := by exact_mod_cast prodEq a ha
    have tEq : (T (key a))^2 = ((M:ℝ)/profile a)/(root a:ℝ) := by
      rw [tsq a ha]
      push_cast
      rw [div_div]
    have te := (eq_div_iff prR.ne').mp tEq
    have sqU : (u a:ℝ)^2 ≤ (T (key a))^2 := by
      apply (mul_le_mul_right (show 0 < (root a:ℝ)^2 by positivity)).mp
      calc
        _ = (((anchor a).prod id:ℕ):ℝ)^2 := by rw [eqR]; ring
        _ ≤ ((M:ℝ)/profile a)*(root a:ℝ) := sq'
        _ = _ := by rw [← te]; ring
    have ub : (u a:ℝ) ≤ T (key a) :=
      (sq_le_sq₀ ur.le (tpos a ha).le).mp sqU
    have scale := slow_low_rank_quotient_scales M (profile a) U (root a) ((anchor a).prod id)
      x (T (key a)) mp hp (by omega) pr pd' (bad a ha).1 x31 (tpos a ha)
      upper cub (tsq a ha)
    have len := slow_low_rank_cube_quotient M (profile a) ((anchor a).prod id) mp hp dp (bad a ha).1 cub
    rw [prodEq a ha] at scale len
    exact ⟨ub,scale.1,scale.2,len⟩
  let G := A.image key
  let rows := fun e => A.filter (fun a => key a=e)
  let F := fun e => (rows e).image u
  let cells := fun e v => (rows e).filter (fun a => u a=v)
  let active := fun b => P.filter (· ∣ b)
  have groups (e : ℕ×ℕ) (he : e ∈ G) :
      0 < e.1 ∧ e.2.Prime ∧ U < e.2 ∧ θ ≤ z e.2 ∧
      (T e)^2 = (M:ℝ)/(e.1*e.2:ℕ) ∧ Real.exp (L/13)*(U:ℝ) ≤ T e := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact ⟨(prof a (pos a ha)).1,qr _ (pq (rp' a ha)),pu _ (rp' a ha),
      (price _ (rp' a ha)).1,tsq a ha,(geom a ha).2.1⟩
  have us (e : ℕ×ℕ) (he : e ∈ G) (v : ℕ) (hv : v ∈ F e) :
      0 < v ∧ (v:ℝ) ≤ T e := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨ha',eq⟩ := mem_filter.mp ha
    rw [← eq]
    exact ⟨upos a ha',(geom a ha').1⟩
  have fac (e : ℕ×ℕ) (he : e ∈ G) (v : ℕ) (hv : v ∈ F e) :
      ∃ D : Finset ℕ, D ⊆ P ∧ D.card ≤ R ∧ D.prod id=v := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨ha',eq⟩ := mem_filter.mp ha
    exact ⟨tail a,(erase_subset _ _).trans (asub a ha'),
      (card_le_card (erase_subset _ _)).trans (data a ha').2.2.2.1,rfl⟩
  have length (e : ℕ×ℕ) (he : e ∈ G) (v : ℕ) (hv : v ∈ F e) :
      Real.exp (4200*Real.log (U:ℝ)) ≤ (M:ℝ)/(e.1*(e.2*v):ℕ) ∧
      Real.exp (L/6) ≤ (M:ℝ)/(e.1*(e.2*v):ℕ) := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨ha',eq⟩ := mem_filter.mp ha
    rw [← eq]
    exact (geom a ha').2.2
  have cutoff (e : ℕ×ℕ) (he : e ∈ G) (v : ℕ) (hv : v ∈ F e) :
      (B:ℝ) ≤ β*((M:ℝ)/(e.1*(e.2*v):ℕ)) :=
    (slow_low_rank_integer_cutoffs L ((M:ℝ)/(e.1*(e.2*v):ℕ)) r rr roomr
      (length e he v hv).2).2.2.2
  have cover (e : ℕ×ℕ) (he : e ∈ G) : rows e ⊆ (F e).biUnion (cells e) := by
    intro a ha
    exact mem_biUnion.mpr ⟨u a,mem_image.mpr ⟨a,ha,rfl⟩,mem_filter.mpr ⟨ha,rfl⟩⟩
  have assigned (e : ℕ×ℕ) (he : e ∈ G) (v : ℕ) (hv : v ∈ F e)
      (a : ℕ) (ha : a ∈ cells e v) :
      e.1*(e.2*v) ∣ a ∧ ∃ D : Finset ℕ,
        D ⊆ Q ∧ D.card ≤ r ∧ D.prod id = a/(e.1*(e.2*v)) := by
    obtain ⟨ha,eqv⟩ := mem_filter.mp ha
    obtain ⟨ha',eqe⟩ := mem_filter.mp ha
    rw [← eqe,← eqv]
    change profile a*(root a*u a) ∣ a ∧ _
    rw [← prodEq a ha']
    exact (data a ha').2.2.2.2.2.2
  have bank (e : ℕ×ℕ) (he : e ∈ G) (v : ℕ) (hv : v ∈ F e)
      (b : ℕ) (hb : b ∈ window s M) (bd : e.1*(e.2*v) ∣ b)
      (clean : ∀ q ∈ primesTo U, ¬q ∣ b/e.1) :
      b ∈ I ∧ profile b=e.1 ∧ e.2 ∈ active b ∧ 1+σ ≤ Y b := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨ha',eq⟩ := mem_filter.mp ha
    rw [← eq] at bd clean ⊢
    change profile a*(root a*u a) ∣ b at bd
    rw [← prodEq a ha'] at bd
    have bp : 0 < b := (Nat.zero_le s).trans_lt (mem_Ioc.mp hb).1
    have hd : profile a ∣ b := (dvd_mul_right _ _).trans bd
    obtain ⟨h,hprop,unique⟩ := slow_exact_profile_partition U b bp
    have eqh : profile b=profile a :=
      (unique _ (prof b bp)).trans (unique _
        ⟨(prof a (pos a ha')).1,hd,(prof a (pos a ha')).2.2.1,clean⟩).symm
    have incl : anchor a ⊆ active b := by
      intro q hq
      exact mem_filter.mpr ⟨asub a ha' hq,
        (dvd_prod_of_mem id hq).trans ((dvd_mul_left _ _).trans bd)⟩
    have le : (anchor a).sum z ≤ (active b).sum z :=
      sum_le_sum_of_subset_of_nonneg incl (fun q _ _ => zn q)
    refine ⟨mem_filter.mpr ⟨hb,?_⟩,eqh,incl (data a ha').2.1,?_⟩
    · rw [eqh]
      exact (bad a ha').2.1
    · change 1+σ ≤ core (profile b)+(active b).sum z
      rw [eqh]
      linarith only [(data a ha').2.2.1,le]
  have paid := pay s M U R r B Z P Q I G F rows cells T L β σ θ profile active z Y
    hu ul rp room (fun q hq => ⟨qr q (pq hq),pu q hq⟩) qr
    cutData.1 cutData.2.1 (Real.exp_pos _) sp tp groups us fac
    (fun e he v hv => (length e he v hv).1) cutoff cover
    (fun e he v hv a ha => src ((mem_filter.mp (mem_filter.mp ha).1).1))
    assigned zn (fun b _ => le_add_of_nonneg_left (cn (profile b))) bank
  have all : A ⊆ G.biUnion rows := by
    intro a ha
    exact mem_biUnion.mpr ⟨key a,mem_image.mpr ⟨a,ha,rfl⟩,mem_filter.mpr ⟨ha,rfl⟩⟩
  have card : (A.card:ℝ) ≤ ∑ e ∈ G, ((rows e).card:ℝ) := by
    exact_mod_cast (card_le_card all).trans (Finset.card_biUnion_le (s := G) (t := rows))
  have vp : 0 < V := by
    apply prod_pos
    intro q hq
    have q2 : (2:ℝ) ≤ q := by exact_mod_cast (mem_filter.mp hq).2.two_le
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have kp : 0 < K := by
    have h : 0 < L/(26*(R:ℝ)) := by linarith only [room]
    dsimp [K]
    positivity
  have jp : 0 < J := by dsimp [J]; positivity
  have ep : 0 < η := by
    have mn : 0 ≤ reciprocalMass Q := sum_nonneg fun _ _ => by positivity
    have lz : 0 < Real.log (Z:ℝ) := Real.log_pos (by exact_mod_cast cutData.1)
    dsimp [η]
    positivity
  exact (mul_le_mul_of_nonneg_left card (by positivity)).trans paid
end
end Erdos708
