import Erdos708.SlowBoundaryPayment

namespace Erdos708
open Finset
noncomputable section

/-!
Source: `reports/03-transfer/erdos708-slow-density-and-fixed-gap.md`,
§7 and §8, “Small rare, expanded saturated” and “Expanded unsaturated,
including no rare”. This is the finite payment for one exact unsaturated
smooth profile, after the §7 source exclusions and removal of large rare
contributions. The exceptional-source estimates and the large-rare
increment payment are separate inputs to the report's final assembly.

The classes and regular label sets below are the actual arithmetic ones.
Only source rows have the at-most-one-small-rare restriction. No restriction
on the number or valuations of rare or regular target primes is imposed.
This file is a candidate pending compilation and allowed-axiom checking by
the integrating session; it does not certify the full slow-density theorem.
-/

private theorem slow_boundary_actual_saturated_labels
    (D G : Finset ℕ) (M a h e : ℕ) (z : ℕ → ℝ) (c T : ℝ)
    (hp : 0 < h) (ep : 0 < e) (ap : 0 < a) (ab : a ≤ M)
    (sub : D ⊆ G) (pr : ∀ p ∈ G, p.Prime)
    (zn : ∀ q, 0 ≤ z q) (price : ∀ p ∈ G, z p ≤ 1)
    (tp : 0 < T) (threshold : T^2 ≤ (M:ℝ)/↑(h*e))
    (div : h*e*D.prod id ∣ a) :
    c+D.sum z ≤ c+
      ((G.filter (fun p => T ≤ (M:ℝ)/↑(h*(e*p)))).filter (· ∣ a)).sum z+1 := by
  classical
  have hr : (0:ℝ) < (h*e:ℕ) := by exact_mod_cast Nat.mul_pos hp ep
  have size : h*e*D.prod id ≤ M := (Nat.le_of_dvd ap div).trans ab
  have fit : ((D.prod id:ℕ):ℝ) ≤ (M:ℝ)/↑(h*e) := by
    apply (le_div_iff₀ hr).mpr
    exact_mod_cast (show D.prod id*(h*e) ≤ M by rwa [mul_comm])
  have labels := slow_saturated_label_selection D ((M:ℝ)/↑(h*e)) T z tp threshold
    (fun p pd => (pr p (sub pd)).pos) (fun p pd => price p (sub pd)) fit
  have inc : D.filter (fun p : ℕ => T ≤ ((M:ℝ)/↑(h*e))/(p:ℝ)) ⊆
      (G.filter (fun p : ℕ => T ≤ (M:ℝ)/↑(h*(e*p)))).filter (· ∣ a) := by
    intro p pd
    obtain ⟨pd,len⟩ := mem_filter.mp pd
    have pa : p ∣ a := (dvd_prod_of_mem id pd).trans ((dvd_mul_left _ _).trans div)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨sub pd,?_⟩,pa⟩
    simpa only [div_div,Nat.cast_mul,mul_assoc] using len
  have sums := sum_le_sum_of_subset_of_nonneg inc (fun q _ _ => zn q)
  linarith only [labels.2,sums]

/-- §8, large rare class: the actual natural-quotient §7 exclusion gives
the escape inequality directly, without a stronger real-quotient premise. -/
theorem slow_actual_large_rare_label
    (D G : Finset ℕ) (M a h e U : ℕ) (z : ℕ → ℝ) (c ξ T : ℝ)
    (hp : 0 < h) (ep : 0 < e) (ap : 0 < a) (ab : a ≤ M)
    (up : 1 ≤ U) (xn : 0 ≤ ξ) (tn : 0 ≤ T)
    (sub : D ⊆ G) (pr : ∀ p ∈ G, p.Prime)
    (cu : c < 1) (ze : z e ≤ 1) (over : 2 < c+z e+D.sum z)
    (div : h*e*D.prod id ∣ a)
    (space : e*D.prod id ≤ M/h/U^4200)
    (large : (M:ℝ)/h < (e:ℝ)^3*(U:ℝ)^2)
    (excluded : ∀ p ∈ D, (M/h/U^4200)*p < (D.prod id)^2)
    (threshold : T^2 ≤ (M:ℝ)/h)
    (second : ∀ (p r : ℕ) (J : List ℕ), p ∈ G →
      (∀ q ∈ J, q ∈ G ∧ q ≤ r) → p*J.prod*r ≤ M →
      z p+(J.map z).sum ≤ 1+ξ) :
    h*e ∣ a ∧ T ≤ (M:ℝ)/↑(h*e) ∧ c+z e+D.sum z ≤ c+z e+1+ξ := by
  classical
  have ne : D.Nonempty := by
    by_contra hn
    have eq : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [eq,sum_empty] at over
    linarith only [over,cu,ze]
  let p := D.max' ne
  have pm : p ∈ D := max'_mem D ne
  have escapeNat : e*p < D.prod id := by
    apply lt_of_not_ge
    intro bad
    have bound : (D.prod id)^2 ≤ (M/h/U^4200)*p := by
      calc
        (D.prod id)^2 = D.prod id*D.prod id := by ring
        _ ≤ (e*p)*D.prod id := Nat.mul_le_mul_right _ bad
        _ = (e*D.prod id)*p := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ space
    exact (not_le_of_gt (excluded p pm)) bound
  have u2 : U^2 ≤ U^4200 := Nat.pow_le_pow_right up (by norm_num)
  have room : e*D.prod id*U^2 ≤ M/h :=
    (Nat.mul_le_mul_left _ u2).trans
      ((Nat.le_div_iff_mul_le (pow_pos (show 0 < U by omega) 4200)).mp space)
  have hr : (0:ℝ) < h := by exact_mod_cast hp
  have roomR : (e:ℝ)*((D.prod id:ℕ):ℝ)*(U:ℝ)^2 ≤ (M:ℝ)/h := by
    apply (le_div_iff₀ hr).mpr
    exact_mod_cast (Nat.mul_le_mul_right h room).trans (Nat.div_mul_le_self M h)
  have geo := slow_large_rare_boundary ((M:ℝ)/h) (e:ℝ) ((D.prod id:ℕ):ℝ)
    (p:ℝ) (U:ℝ) (by exact_mod_cast ep)
    (by exact_mod_cast (pr p (sub pm)).one_le) (by exact_mod_cast up)
    roomR large (by exact_mod_cast escapeNat)
  have below : ∀ q ∈ D, q ≤ e := by
    intro q hq
    have qp : (q:ℝ) ≤ p := by exact_mod_cast le_max' D q hq
    exact_mod_cast (qp.trans geo.1.le)
  have fit : e*D.prod id ≤ M := by
    have size := (Nat.le_of_dvd ap div).trans ab
    calc
      e*D.prod id = 1*(e*D.prod id) := by simp
      _ ≤ h*(e*D.prod id) := Nat.mul_le_mul_right _ hp
      _ = h*e*D.prod id := by ring
      _ ≤ M := size
  have load := slow_regular_load_with_reserved_prime D G M e z ξ sub xn below fit second
  have prod : h*1*e^2 ≤ M := by
    have b := (lt_div_iff₀ hr).mp geo.2.1
    have b' : (h:ℝ)*1*(e:ℝ)^2 ≤ M := by nlinarith only [b]
    exact_mod_cast b'
  have len := slow_boundary_second_label_quotient M h 1 e T hp (by decide) ep
    prod tn (by simpa using threshold)
  refine ⟨(dvd_mul_right (h*e) (D.prod id)).trans div,?_,?_⟩
  · simpa using len.2
  · linarith only [load]

/-- §8: payment of the actual small-rare and no-rare surviving overloads.
The `second` hypothesis is exactly the regular-price bound supplied by §4
(6), in the finite `slow_regular_second_maximum` form (including `4 ≤ r`).
Its empty-list extension is proved from the price cap below. The explicit
global nonnegativity hypothesis corresponds to extending the original
prime prices by zero away from `primesTo M`.

`single` is the surviving-source conclusion of §7. The cutoff and sieve
scale hypotheses are the finite inequalities used in §8 (10); no source
payment, target load domination, class assignment, or label geometry is
assumed as an extra premise. -/
theorem slow_actual_small_no_rare_boundary_payment
    (A E Greg : Finset ℕ) (s M h U : ℕ) (ell c ξ K P₀ : ℝ)
    (z : ℕ → ℝ)
    (hp : 0 < h) (hu : 4 ≤ U) (vl : 20 ≤ Real.log (U:ℝ))
    (el : 21 ≤ ell) (cn : 0 ≤ c) (cu : c < 1) (xn : 0 ≤ ξ)
    (zn : ∀ q, 0 ≤ z q)
    (price : ∀ q ∈ primesTo M, 0 ≤ z q ∧ z q ≤ 1)
    (es : E ⊆ primesTo M) (gs : Greg ⊆ primesTo M)
    (rare : ∀ q ∈ E, U < q ∧ (q:ℝ) ≤ K)
    (regular : ∀ q ∈ Greg, U < q) (dis : Disjoint E Greg)
    (smooth : ∀ q : ℕ, q.Prime → q ∣ h → q ∈ primesTo U)
    (src : A ⊆ window 0 M)
    (profile : ∀ a ∈ A, h ∣ a ∧ ∀ q ∈ primesTo U, ¬q ∣ a/h)
    (single : ∀ a ∈ A, (E.filter (· ∣ a)).card ≤ 1)
    (over : ∀ a ∈ A, 2 < c+((E∪Greg).filter (· ∣ a)).sum z)
    (second : ∀ (p r : ℕ) (J : List ℕ), p ∈ Greg →
      (∀ q ∈ J, q ∈ Greg ∧ q ≤ r) → 4 ≤ r → p*J.prod*r ≤ M →
      z p+(J.map z).sum ≤ 1+ξ)
    (mp : 0 < M) (kn : 0 ≤ K)
    (cut : K^3*(U:ℝ)^2 ≤ (M:ℝ)/h)
    (scale : (U:ℝ)^2 ≤ (M:ℝ)/h)
    (pcut : P₀^3 ≤ (M:ℝ)/h)
    (sieve : Real.exp (200*ell*Real.log (U:ℝ)) ≤ P₀) :
    let Y₀ := fun b : ℕ => c+((E∪Greg).filter (· ∣ b)).sum z
    let I := (window s M).filter (fun b => h ∣ b ∧
      ∀ q ∈ primesTo U, ¬q ∣ b/h)
    let C := Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
    let ε := 5*Real.exp (9/10)*Real.exp (-90*ell)+72*C*reciprocalMass E
    ε ≤ 1/2 →
    (∑ a ∈ A, max (Y₀ a-2) 0) ≤
      (1+4*ε)*(∑ b ∈ I, max (Y₀ b-1) 0)+ξ*(A.card:ℝ) := by
  classical
  intro Y₀ I C ε small
  let F := insert 1 E
  let R := fun e : ℕ => E.filter (fun q => e=1 ∨ q<e)
  let rows := fun e : ℕ => A.filter (fun a =>
    e ∣ a ∧ ∀ q ∈ R e, ¬q ∣ a)
  let core := fun e : ℕ => c+(if e=1 then 0 else z e)
  let T := fun e : ℕ => max P₀ ((e:ℝ)*U)
  let P := fun e : ℕ => if 1 ≤ core e then
    Greg.filter (fun p => T e ≤ (M:ℝ)/↑(h*(e*p))) else
    Greg.filter (fun p => h*e*p^2 ≤ M)
  let D := fun a : ℕ => Greg.filter (· ∣ a)
  have prE (q : ℕ) (hq : q ∈ E) : q.Prime := (mem_filter.mp (es hq)).2
  have prG (q : ℕ) (hq : q ∈ Greg) : q.Prime := (mem_filter.mp (gs hq)).2
  have up : 0 < U := by omega
  have pp : 0 < P₀ := (Real.exp_pos _).trans_le sieve
  have apos (a : ℕ) (ha : a ∈ A) : 0 < a := (mem_Ioc.mp (src ha)).1
  have abound (a : ℕ) (ha : a ∈ A) : a ≤ M := by
    simpa using (mem_Ioc.mp (src ha)).2
  have ep (e : ℕ) (he : e ∈ F) : 0 < e := by
    rcases mem_insert.mp he with rfl|ee
    · norm_num
    · exact (prE e ee).pos
  have not_smooth (q : ℕ) (pq : q.Prime) (uq : U < q) : ¬q ∣ h := by
    intro qh
    have qu := smooth q pq qh
    have bound := mem_range.mp (mem_filter.mp qu).1
    omega
  have free_prime (p : ℕ) (pp' : p.Prime) (pu : U < p) :
      ∀ q ∈ primesTo U, ¬q ∣ p := by
    intro q qu qd
    have eq := (Nat.prime_dvd_prime_iff_eq (mem_filter.mp qu).2 pp').mp qd
    have bound := mem_range.mp (mem_filter.mp qu).1
    omega
  have copE (e : ℕ) (he : e ∈ F) : h.Coprime e := by
    rcases mem_insert.mp he with rfl|ee
    · exact Nat.coprime_one_right _
    · exact ((prE e ee).coprime_iff_not_dvd.mpr
        (not_smooth e (prE e ee) (rare e ee).1)).symm
  have freeE (e : ℕ) (he : e ∈ F) : ∀ q ∈ primesTo U, ¬q ∣ e := by
    rcases mem_insert.mp he with rfl|ee
    · intro q qu
      exact (show q.Prime from (mem_filter.mp qu).2).not_dvd_one
    · exact free_prime e (prE e ee) (rare e ee).1
  have copGreg (e : ℕ) (he : e ∈ F) (p : ℕ) (pg : p ∈ Greg) :
      (h*e).Coprime p := by
    apply ((prG p pg).coprime_iff_not_dvd.mpr ?_).symm
    intro dv
    rcases (prG p pg).dvd_mul.mp dv with ph|pe
    · exact not_smooth p (prG p pg) (regular p pg) ph
    · rcases mem_insert.mp he with one|ee
      · exact (prG p pg).not_dvd_one (one ▸ pe)
      · have eq := (Nat.prime_dvd_prime_iff_eq (prG p pg) (prE e ee)).mp pe
        exact (disjoint_left.mp dis) (eq.symm ▸ ee) pg
  have psub (e : ℕ) : P e ⊆ Greg := by
    dsimp only [P]
    split <;> exact filter_subset _ _
  have row_sub (e : ℕ) : rows e ⊆ A := filter_subset _ _
  have row_profile (e : ℕ) (he : e ∈ F) (a : ℕ) (ha : a ∈ rows e) :
      h*e ∣ a ∧ ∀ q ∈ primesTo U, ¬q ∣ a/h := by
    obtain ⟨aa,ed,_⟩ := mem_filter.mp ha
    exact ⟨(copE e he).mul_dvd_of_dvd_of_dvd (profile a aa).1 ed,(profile a aa).2⟩
  have sum_split (b : ℕ) : ((E∪Greg).filter (· ∣ b)).sum z =
      (E.filter (· ∣ b)).sum z+(D b).sum z := by
    rw [filter_union,sum_union (dis.mono (filter_subset _ _) (filter_subset _ _))]
  have source_core (e : ℕ) (he : e ∈ F) (a : ℕ) (ha : a ∈ rows e) :
      Y₀ a = core e+(D a).sum z := by
    obtain ⟨aa,ed,ban⟩ := mem_filter.mp ha
    have re : (E.filter (· ∣ a)).sum z = if e=1 then 0 else z e := by
      by_cases one : e=1
      · have empty : E.filter (· ∣ a) = ∅ := by
          apply filter_eq_empty_iff.mpr
          intro q qe qd
          exact ban q (mem_filter.mpr ⟨qe,Or.inl one⟩) qd
        simp [one,empty]
      · have ee : e ∈ E := (mem_insert.mp he).resolve_left one
        have em : e ∈ E.filter (· ∣ a) := mem_filter.mpr ⟨ee,ed⟩
        have eq : E.filter (· ∣ a) = {e} := by
          ext q
          constructor
          · intro qm
            exact mem_singleton.mpr (card_le_one.mp (single a aa) q qm e em)
          · intro qm
            exact (mem_singleton.mp qm).symm ▸ em
        simp [one,eq]
    dsimp only [Y₀,core]
    rw [sum_split,re]
    ring
  have source_product (e : ℕ) (he : e ∈ F) (a : ℕ) (ha : a ∈ rows e) :
      h*e*(D a).prod id ∣ a := by
    have aa : a ∈ A := row_sub e ha
    have incl : D a ⊆ a.primeFactors := by
      intro p pd
      obtain ⟨pg,pa⟩ := mem_filter.mp pd
      exact Nat.mem_primeFactors.mpr ⟨prG p pg,pa,(apos a aa).ne'⟩
    have dvdD : (D a).prod id ∣ a :=
      (prod_dvd_prod_of_subset (D a) a.primeFactors id incl).trans
        (by simpa using Nat.prod_primeFactors_dvd a)
    have cop : (h*e).Coprime ((D a).prod id) :=
      Nat.coprime_prod_right_iff.mpr (fun p pd => copGreg e he p (mem_filter.mp pd).1)
    exact cop.mul_dvd_of_dvd_of_dvd (row_profile e he a ha).1 dvdD
  have second' (p r : ℕ) (J : List ℕ) (pg : p ∈ Greg)
      (js : ∀ q ∈ J, q ∈ Greg ∧ q ≤ r) (fit : p*J.prod*r ≤ M) :
      z p+(J.map z).sum ≤ 1+ξ := by
    by_cases large : 4 ≤ r
    · exact second p r J pg js large fit
    · cases J with
      | nil =>
        simp only [List.map_nil,List.sum_nil,add_zero]
        linarith only [(price p (gs pg)).2,xn]
      | cons q J =>
        have qr := js q (by simp)
        have uq := regular q qr.1
        omega
  have threshold (e : ℕ) (he : e ∈ F) : (T e)^2 ≤ (M:ℝ)/↑(h*e) :=
    slow_boundary_profile_threshold E M h U e K P₀ (ep e he) up pp.le he
      (fun q qe => (rare q qe).2) cut scale pcut
  have tp (e : ℕ) : 0 < T e := pp.trans_le (le_max_left _ _)
  have base_fit (e : ℕ) (he : e ∈ F) : h*e ≤ M := by
    have er : (1:ℝ) ≤ e := by exact_mod_cast (show 1 ≤ e from ep e he)
    have ur : (1:ℝ) ≤ U := by exact_mod_cast (show 1 ≤ U by omega)
    have te : 1 ≤ T e := by
      have prod : (1:ℝ) ≤ (e:ℝ)*U := by
        simpa only [one_mul] using mul_le_mul er ur (by norm_num : (0:ℝ) ≤ 1)
          (Nat.cast_nonneg e)
      exact prod.trans (le_max_right _ _)
    have one : 1 ≤ (M:ℝ)/↑(h*e) := by
      have sq : 1 ≤ (T e)^2 := by nlinarith [sq_nonneg (T e-1)]
      exact sq.trans (threshold e he)
    have hr : (0:ℝ) < (h*e:ℕ) := by exact_mod_cast Nat.mul_pos hp (ep e he)
    have bound : ((h*e:ℕ):ℝ) ≤ M := by
      simpa only [one_mul] using (le_div_iff₀ hr).mp one
    exact_mod_cast bound
  have selections (e a : ℕ) : ∃ q : ℕ,
      (e ∈ F ∧ core e < 1 ∧ a ∈ rows e) →
      q ∈ D a ∧ h*(e*q) ∣ a ∧ h*e*q^2 ≤ M ∧
        Y₀ a ≤ core e+z q+1+ξ := by
    by_cases ok : e ∈ F ∧ core e < 1 ∧ a ∈ rows e
    · have aa : a ∈ A := row_sub e ok.2.2
      have ov : 2 < core e+(D a).sum z := by
        rw [← source_core e ok.1 a ok.2.2]
        exact over a aa
      obtain ⟨q,qd,dvd,sq,load⟩ := slow_boundary_actual_second_label (D a) Greg
        M a h e z (core e) ξ hp (ep e ok.1) (apos a aa) (abound a aa)
        (filter_subset _ _) prG (fun p pg => (price p (gs pg)).2) ok.2.1 ov
        (source_product e ok.1 a ok.2.2) second'
      exact ⟨q,fun _ => ⟨qd,dvd,sq,by rwa [source_core e ok.1 a ok.2.2]⟩⟩
    · exact ⟨1,fun bad => (ok bad).elim⟩
  choose label label_spec using selections
  have assigned (e : ℕ) (he : e ∈ F) (unsat : core e < 1)
      (a : ℕ) (ha : a ∈ rows e) : label e a ∈ P e ∧ h*(e*label e a) ∣ a := by
    obtain ⟨qd,dvd,sq,_⟩ := label_spec e a ⟨he,unsat,ha⟩
    refine ⟨?_,dvd⟩
    dsimp only [P]
    rw [if_neg (not_le.mpr unsat)]
    exact mem_filter.mpr ⟨(mem_filter.mp qd).1,sq⟩
  have upperU (e : ℕ) (he : e ∈ F) (unsat : core e < 1)
      (a : ℕ) (ha : a ∈ rows e) : Y₀ a ≤ core e+z (label e a)+1+ξ :=
    (label_spec e a ⟨he,unsat,ha⟩).2.2.2
  have upperS (e : ℕ) (he : e ∈ F) (sat : 1 ≤ core e)
      (a : ℕ) (ha : a ∈ rows e) : Y₀ a ≤ core e+((P e).filter (· ∣ a)).sum z+1 := by
    have aa : a ∈ A := row_sub e ha
    have load := slow_boundary_actual_saturated_labels (D a) Greg M a h e z (core e) (T e)
      hp (ep e he) (apos a aa) (abound a aa) (filter_subset _ _) prG
      zn (fun p pg => (price p (gs pg)).2) (tp e) (threshold e he)
      (source_product e he a ha)
    change core e+(D a).sum z ≤ core e+
      ((Greg.filter (fun p => T e ≤ (M:ℝ)/↑(h*(e*p)))).filter (· ∣ a)).sum z+1 at load
    rw [source_core e he a ha]
    dsimp only [P]
    rw [if_pos sat]
    exact load
  have coreN (e : ℕ) (_he : e ∈ F) : 0 ≤ core e := by
    dsimp only [core]
    split <;> linarith [zn e]
  have free (e : ℕ) (he : e ∈ F) (d : ℕ) (hd : d ∈ insert 1 (P e)) :
      ∀ q ∈ primesTo U, ¬q ∣ e*d := by
    intro q qu dv
    have qpr : q.Prime := (mem_filter.mp qu).2
    rcases qpr.dvd_mul.mp dv with qe|qd
    · exact freeE e he q qu qe
    · rcases mem_insert.mp hd with one|dd
      · exact qpr.not_dvd_one (one ▸ qd)
      · exact free_prime d (prG d (psub e dd)) (regular d (psub e dd)) q qu qd
  have labels (e : ℕ) (he : e ∈ F) (d : ℕ) (hd : d ∈ insert 1 (P e)) :
      h*e*d^2 ≤ M ∨ (e≠1 ∧ max P₀ ((e:ℝ)*U) ≤ (M:ℝ)/↑(h*(e*d))) := by
    rcases mem_insert.mp hd with one|dd
    · exact Or.inl (by simpa [one] using base_fit e he)
    · by_cases sat : 1 ≤ core e
      · have e1 : e ≠ 1 := by
          intro one
          have : core e = c := by simp [core,one]
          linarith only [sat,this,cu]
        have pm : d ∈ Greg.filter (fun p => T e ≤ (M:ℝ)/↑(h*(e*p))) := by
          simpa only [P,if_pos sat] using dd
        exact Or.inr ⟨e1,(mem_filter.mp pm).2⟩
      · have pm : d ∈ Greg.filter (fun p => h*e*p^2 ≤ M) := by
          simpa only [P,if_neg sat] using dd
        exact Or.inl (mem_filter.mp pm).2
  have rare_data (q : ℕ) (qe : q ∈ E) :
      q.Prime ∧ U < q ∧ (q:ℝ) ≤ K ∧ ¬q ∣ h :=
    ⟨prE q qe,(rare q qe).1,(rare q qe).2,
      not_smooth q (prE q qe) (rare q qe).1⟩
  have regular_data (e : ℕ) (_he : e ∈ F) (p : ℕ) (pm : p ∈ P e) :
      p.Prime ∧ p ∉ E := by
    have pg := psub e pm
    exact ⟨prG p pg,fun pe => (disjoint_left.mp dis) pe pg⟩
  have target_load (e : ℕ) (he : e ∈ F) (b : ℕ)
      (hb : b ∈ I.filter (fun b => e ∣ b ∧ ∀ q ∈ R e, ¬q ∣ b)) :
      core e+((P e).filter (· ∣ b)).sum z ≤ Y₀ b := by
    obtain ⟨_,ed,_⟩ := mem_filter.mp hb
    have small_load : (if e=1 then 0 else z e) ≤ (E.filter (· ∣ b)).sum z := by
      by_cases one : e=1
      · simp only [if_pos one]
        exact sum_nonneg (fun q _ => zn q)
      · rw [if_neg one]
        have ee : e ∈ E := (mem_insert.mp he).resolve_left one
        exact single_le_sum (fun q _ => zn q) (mem_filter.mpr ⟨ee,ed⟩)
    have reg_load : ((P e).filter (· ∣ b)).sum z ≤ (D b).sum z :=
      sum_le_sum_of_subset_of_nonneg (filter_subset_filter (fun q => q ∣ b) (psub e))
        (fun q _ _ => zn q)
    dsimp only [core,Y₀]
    rw [sum_split]
    linarith only [small_load,reg_load]
  have pay := slow_actual_profile_boundary_from_labels A E ∅ ∅ rows P s M h U
    ell c ξ z Y₀ Y₀ core (fun _ => 1) label hp (by omega) vl el cn cu.le xn
    prE copE ep zn (by simp)
    (fun e _ => (row_sub e).trans src) (by simp)
    (by intro e _; simp only [sdiff_empty]; rfl)
    (by simp) (by simp) (by simp) (by simp)
    coreN row_profile (fun e he p pm => copGreg e he p (psub e pm))
    assigned upperS upperU free K P₀ mp kn pp.le rare_data regular_data
    cut scale pcut sieve labels
  apply pay small
  · intro b _
    constructor
    · dsimp only [Y₀]
      exact le_add_of_nonneg_right (sum_nonneg (fun q _ => zn q))
    · simp
  · exact target_load

end
end Erdos708
