import Erdos708.SlowActualBoundary

namespace Erdos708
open Finset
noncomputable section

/-!
Source: `reports/03-transfer/erdos708-slow-density-and-fixed-gap.md`,
§8, “Large rare class”. The source is the surviving large-rare class of
one exact unsaturated smooth profile. Its reserve and forbidden regular
anchors are the preceding §§6–7 conclusions, not additional payments.
Only the actual hinge increment is used on the target.
-/

/-- §8: select the actual unique large rare divisor, derive its bank
length and source load from the natural reserve and §7 exclusion, then
pay its charge only from the large-rare hinge increment. -/
theorem slow_actual_large_rare_increment_payment
    (A E G : Finset ℕ) (s M h U : ℕ) (ell c ξ T : ℝ) (z : ℕ → ℝ)
    (hp : 0 < h) (hu : 4 ≤ U) (vl : 20 ≤ Real.log (U:ℝ))
    (el : 21 ≤ ell) (cn : 0 ≤ c) (cu : c < 1) (xn : 0 ≤ ξ)
    (zn : ∀ q, 0 ≤ z q)
    (price : ∀ q ∈ primesTo M, 0 ≤ z q ∧ z q ≤ 1)
    (es : E ⊆ primesTo M) (gs : G ⊆ primesTo M)
    (rare : ∀ q ∈ E, U < q) (regular : ∀ q ∈ G, U < q)
    (dis : Disjoint E G)
    (smooth : ∀ q : ℕ, q.Prime → q ∣ h → q ∈ primesTo U)
    (src : A ⊆ window 0 M)
    (profile : ∀ a ∈ A, h ∣ a ∧ ∀ q ∈ primesTo U, ¬q ∣ a/h)
    (single : ∀ a ∈ A, (E.filter (· ∣ a)).card ≤ 1)
    (present : ∀ a ∈ A, ∃ e ∈ E, e ∣ a ∧
      (M:ℝ)/h < (e:ℝ)^3*(U:ℝ)^2)
    (over : ∀ a ∈ A, 2 < c+((E∪G).filter (· ∣ a)).sum z)
    (reserve : ∀ a ∈ A, ((E∪G).filter (· ∣ a)).prod id ≤ M/h/U^4200)
    (excluded : ∀ a ∈ A, ∀ p ∈ G.filter (· ∣ a),
      (M/h/U^4200)*p < ((G.filter (· ∣ a)).prod id)^2)
    (second : ∀ (p r : ℕ) (J : List ℕ), p ∈ G →
      (∀ q ∈ J, q ∈ G ∧ q ≤ r) → 4 ≤ r → p*J.prod*r ≤ M →
      z p+(J.map z).sum ≤ 1+ξ)
    (tn : 0 ≤ T) (threshold : T^2 ≤ (M:ℝ)/h)
    (sieve : Real.exp (200*ell*Real.log (U:ℝ)) ≤ T) :
    let B := E.filter (fun e : ℕ => (M:ℝ)/h < (e:ℝ)^3*(U:ℝ)^2)
    let Y := fun b : ℕ => c+((E∪G).filter (· ∣ b)).sum z
    let Y₀ := fun b : ℕ => c+(((E\B)∪G).filter (· ∣ b)).sum z
    let I := (window s M).filter (fun b => h ∣ b ∧
      ∀ q ∈ primesTo U, ¬q ∣ b/h)
    let ε := 5*Real.exp (9/10)*Real.exp (-90*ell)
    ε ≤ 1/2 →
    (∑ a ∈ A, max (Y a-2) 0) ≤
      (1+4*ε)*(∑ b ∈ I, (max (Y b-1) 0-max (Y₀ b-1) 0))+
        ξ*(A.card:ℝ) := by
  classical
  intro B Y Y₀ I ε small
  let D := fun a : ℕ => G.filter (· ∣ a)
  let Q := B.filter (fun e : ℕ => T ≤ (M:ℝ)/↑(h*e))
  have bs : B ⊆ E := filter_subset _ _
  have qs : Q ⊆ B := filter_subset _ _
  have prE (q : ℕ) (qe : q ∈ E) : q.Prime := (mem_filter.mp (es qe)).2
  have prG (q : ℕ) (qg : q ∈ G) : q.Prime := (mem_filter.mp (gs qg)).2
  have apos (a : ℕ) (ha : a ∈ A) : 0 < a := (mem_Ioc.mp (src ha)).1
  have abound (a : ℕ) (ha : a ∈ A) : a ≤ M := by
    simpa only [zero_add] using (mem_Ioc.mp (src ha)).2
  have selections (a : ℕ) : ∃ e : ℕ, a ∈ A → e ∈ B ∧ e ∣ a := by
    by_cases aa : a ∈ A
    · obtain ⟨e,ee,ed,large⟩ := present a aa
      exact ⟨e,fun _ => ⟨mem_filter.mpr ⟨ee,large⟩,ed⟩⟩
    · exact ⟨1,fun bad => (aa bad).elim⟩
  choose label label_spec using selections
  have singleton (a : ℕ) (ha : a ∈ A) : E.filter (· ∣ a) = {label a} := by
    have em : label a ∈ E.filter (· ∣ a) :=
      mem_filter.mpr ⟨bs (label_spec a ha).1,(label_spec a ha).2⟩
    ext q
    constructor
    · intro qm
      exact mem_singleton.mpr (card_le_one.mp (single a ha) q qm (label a) em)
    · intro qm
      exact (mem_singleton.mp qm).symm ▸ em
  have source_sum (a : ℕ) (ha : a ∈ A) :
      Y a = c+z (label a)+(D a).sum z := by
    dsimp only [Y,D]
    rw [filter_union,sum_union (dis.mono (filter_subset _ _) (filter_subset _ _)),
      singleton a ha,sum_singleton]
    simp only [add_assoc]
  have source_prod (a : ℕ) (ha : a ∈ A) :
      ((E∪G).filter (· ∣ a)).prod id = label a*(D a).prod id := by
    dsimp only [D]
    rw [filter_union,prod_union (dis.mono (filter_subset _ _) (filter_subset _ _)),
      singleton a ha]
    simp only [prod_singleton,id_eq]
  have product_dvd (a : ℕ) (ha : a ∈ A) : h*label a*(D a).prod id ∣ a := by
    let S := (E∪G).filter (· ∣ a)
    have primes (q : ℕ) (qs' : q ∈ S) : q.Prime ∧ U < q := by
      obtain ⟨qe,qd⟩ := mem_filter.mp qs'
      rcases mem_union.mp qe with qe|qg
      · exact ⟨prE q qe,rare q qe⟩
      · exact ⟨prG q qg,regular q qg⟩
    have incl : S ⊆ a.primeFactors := by
      intro q qm
      exact Nat.mem_primeFactors.mpr
        ⟨(primes q qm).1,(mem_filter.mp qm).2,(apos a ha).ne'⟩
    have div : S.prod id ∣ a :=
      (prod_dvd_prod_of_subset S a.primeFactors id incl).trans
        (by simpa using Nat.prod_primeFactors_dvd a)
    have cop : h.Coprime (S.prod id) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q qm
      apply ((primes q qm).1.coprime_iff_not_dvd.mpr ?_).symm
      intro qh
      have smallq := mem_range.mp (mem_filter.mp (smooth q (primes q qm).1 qh)).1
      have largeq := (primes q qm).2
      omega
    have result := cop.mul_dvd_of_dvd_of_dvd (profile a ha).1 div
    change h*(((E∪G).filter (· ∣ a)).prod id) ∣ a at result
    simpa only [source_prod a ha,mul_assoc] using result
  have second' (p r : ℕ) (J : List ℕ) (pg : p ∈ G)
      (js : ∀ q ∈ J, q ∈ G ∧ q ≤ r) (fit : p*J.prod*r ≤ M) :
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
  have geometry (a : ℕ) (ha : a ∈ A) :
      h*label a ∣ a ∧ T ≤ (M:ℝ)/↑(h*label a) ∧
        Y a ≤ c+z (label a)+1+ξ := by
    have em := label_spec a ha
    have ee := bs em.1
    have ov : 2 < c+z (label a)+(D a).sum z := by
      rw [← source_sum a ha]
      exact over a ha
    have space : label a*(D a).prod id ≤ M/h/U^4200 := by
      rw [← source_prod a ha]
      exact reserve a ha
    have result := slow_actual_large_rare_label (D a) G M a h (label a) U z c ξ T
      hp (prE (label a) ee).pos (apos a ha) (abound a ha) (by omega) xn tn
      (filter_subset _ _) prG cu (price (label a) (es ee)).2 ov
      (product_dvd a ha) space (mem_filter.mp em.1).2 (excluded a ha) threshold second'
    exact ⟨result.1,result.2.1,by rw [source_sum a ha]; exact result.2.2⟩
  have assigned (a : ℕ) (ha : a ∈ A) : label a ∈ Q ∧ h*label a ∣ a ∧
      ∀ p ∈ primesTo U, ¬p ∣ a/h :=
    ⟨mem_filter.mpr ⟨(label_spec a ha).1,(geometry a ha).2.1⟩,
      (geometry a ha).1,(profile a ha).2⟩
  have free (e : ℕ) (eq : e ∈ Q) : ∀ p ∈ primesTo U, ¬p ∣ e := by
    intro p pu pe
    have ee := bs (qs eq)
    have same := (Nat.prime_dvd_prime_iff_eq (mem_filter.mp pu).2 (prE e ee)).mp pe
    have bound := mem_range.mp (mem_filter.mp pu).1
    have rough := rare e ee
    omega
  have splitE (b : ℕ) : (E.filter (· ∣ b)).sum z =
      ((E\B).filter (· ∣ b)).sum z+(B.filter (· ∣ b)).sum z := by
    calc
      _ = (((E\B)∪B).filter (· ∣ b)).sum z := by rw [sdiff_union_of_subset bs]
      _ = _ := by
        rw [filter_union,sum_union
          ((disjoint_sdiff : Disjoint B (E\B)).symm.mono
            (filter_subset _ _) (filter_subset _ _))]
  have target_split (b : ℕ) : Y b = Y₀ b+(B.filter (· ∣ b)).sum z := by
    dsimp only [Y,Y₀]
    simp only [filter_union]
    rw [sum_union (dis.mono (filter_subset _ _) (filter_subset _ _)),
      sum_union ((dis.mono sdiff_subset (Subset.refl G)).mono
        (filter_subset _ _) (filter_subset _ _)),splitE]
    ring
  have pay := slow_large_rare_increment_payment A Q s M h U ell c z Y₀ Y label
    hp (by omega) vl el cn cu.le (fun q _ => zn q) src assigned free
    (fun q hq => sieve.trans (mem_filter.mp hq).2) small (by
      intro b _
      constructor
      · exact le_add_of_nonneg_right (sum_nonneg (fun q _ => zn q))
      · rw [target_split]
        exact add_le_add_left (sum_le_sum_of_subset_of_nonneg
          (filter_subset_filter (fun q => q ∣ b) qs) (fun q _ _ => zn q)) _)
  have source : (∑ a ∈ A, max (Y a-2) 0) ≤
      (∑ a ∈ A, max (c+z (label a)-1) 0)+ξ*(A.card:ℝ) := by
    calc
      _ ≤ ∑ a ∈ A, (max (c+z (label a)-1) 0+ξ) := by
        apply sum_le_sum
        intro a ha
        apply max_le
        · linarith only [(geometry a ha).2.2,le_max_left (c+z (label a)-1) (0:ℝ)]
        · linarith only [xn,le_max_right (c+z (label a)-1) (0:ℝ)]
      _ = _ := by rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (A.card:ℝ)]
  exact source.trans (add_le_add_right pay _)

end
end Erdos708
