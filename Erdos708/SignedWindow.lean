import Erdos708.LargeMAsymptotic
import Erdos708.Shifts

namespace Erdos708
open Finset

def signedWindow (x : ℤ) (M : ℕ) := Ioc x (x+(M : ℤ))

def signedCovers (M : ℕ) (A : Finset ℕ) (B : Finset ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j → p^j ≤ M →
    countLevel A (p^j) ≤ (B.filter (fun b => ((p^j : ℕ) : ℤ) ∣ b)).card

noncomputable def signedH (M : ℕ) (A : Finset ℕ) (I : Finset ℤ) :=
  sInf {k : ℕ | ∃ B ⊆ I, signedCovers M A B ∧ B.card = k}

private theorem signed_window_transport (A : Finset ℕ) (M : ℕ) (x : ℤ) :
    ∃ s : ℕ, ∀ B ⊆ window s M, Covers M A B →
      ∃ C ⊆ signedWindow x M, signedCovers M A C ∧ C.card = B.card := by
  let L := shiftPeriod M
  have lp : 0 < L := by
    apply Nat.pos_of_ne_zero
    intro eq
    obtain ⟨d,hd,d0⟩ := lcm_eq_zero_iff.mp eq
    have := (mem_Icc.mp hd).1
    change d = 0 at d0
    omega
  let shift := (x.natAbs+1)*L
  have big : x.natAbs ≤ shift := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ lp)
  have nonneg : 0 ≤ x + (shift : ℤ) := by
    have h : -x ≤ ((-x).natAbs : ℤ) := Int.le_natAbs
    rw [Int.natAbs_neg] at h
    omega
  let s := (x + (shift : ℤ)).toNat
  have sx : (s : ℤ) = x + (shift : ℤ) := Int.toNat_of_nonneg nonneg
  refine ⟨s,?_⟩
  intro B sub cov
  let f := fun b : ℕ => (b : ℤ)-(shift : ℤ)
  have inj : Function.Injective f := by
    intro a b eq
    dsimp [f] at eq
    omega
  have inside : B.image f ⊆ signedWindow x M := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    have am := mem_Ioc.mp (sub ha)
    apply mem_Ioc.mpr
    dsimp [f]
    omega
  have noLoss : signedCovers M A (B.image f) := by
    intro p hp j hj small
    let q := p^j
    have qm : q ∣ L := dvd_lcm (f := id)
      (mem_Icc.mpr ⟨pow_pos hp.pos j,small⟩ : q ∈ Icc 1 M)
    have qs : (q : ℤ) ∣ (shift : ℤ) := by
      exact_mod_cast qm.trans (dvd_mul_left L (x.natAbs+1))
    have holds (b : ℕ) : q ∣ b → (q : ℤ) ∣ f b :=
      fun h => dvd_sub (Int.natCast_dvd_natCast.mpr h) qs
    apply (cov p hp j hj small).trans
    unfold countLevel
    rw [filter_image]
    rw [card_image_of_injective _ inj]
    exact card_le_card (fun b hb => ⟨(mem_filter.mp hb).1,holds b (mem_filter.mp hb).2⟩ |> mem_filter.mpr)
  exact ⟨B.image f,inside,noLoss,card_image_of_injective B inj⟩

/-- Translate to a positive window by a multiple of all the tested
levels. Translation preserves cardinality and every level count,
including at zero in the signed window. -/
theorem signedH_le_positive_window (A : Finset ℕ) (M : ℕ) (x : ℤ)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) :
    ∃ s : ℕ, signedH M A (signedWindow x M) ≤ H M A (window s M) := by
  obtain ⟨s,transfer⟩ := signed_window_transport A M x
  let I := window s M
  have nonempty : (sizes I (Covers M A)).Nonempty :=
    ⟨I.card,I,Finset.Subset.rfl,whole_window_covers s bounds,rfl⟩
  obtain ⟨B,sub,cov,card⟩ := Nat.sInf_mem nonempty
  obtain ⟨C,csub,ccov,ccard⟩ := transfer B sub cov
  exact ⟨s,Nat.sInf_le ⟨C,csub,ccov,ccard.trans card⟩⟩

/-- The uniform large-M result for every integer shift as in the
original report. -/
theorem signedH_largeM_asymptotic (ε : ℝ) (eps : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (A : Finset ℕ) (M : ℕ) (x : ℤ),
      N ≤ A.card →
      (∀ a ∈ A, 0 < a ∧ a ≤ M) →
      (A.card : ℝ)^(3/2+ε) ≤ M →
      (signedH M A (signedWindow x M) : ℝ) ≤ 2*A.card + 304*(A.card : ℝ)^(1-c) := by
  obtain ⟨c,cp,N,h⟩ := H_largeM_asymptotic ε eps
  refine ⟨c,cp,N,?_⟩
  intro A M x size bounds large
  obtain ⟨s,hs⟩ := signedH_le_positive_window A M x bounds
  exact (by exact_mod_cast hs : (signedH M A (signedWindow x M) : ℝ) ≤
    H M A (window s M)).trans (h A M s size bounds large)

/-- The finite cubic bound also holds for every integer shift. -/
theorem signedH_le_two_sub_one_of_cube (A : Finset ℕ) (M : ℕ) (x : ℤ) (ne : A.Nonempty)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) (large : (2*A.card-1)^3 ≤ M) :
    signedH M A (signedWindow x M) ≤ 2*A.card-1 := by
  obtain ⟨s,hs⟩ := signedH_le_positive_window A M x bounds
  exact hs.trans (H_le_two_sub_one_of_cube A M s ne bounds large)

def signedAdmissible (A : Finset ℕ) (B : Finset ℤ) : Prop :=
  (∏ a ∈ A, (a : ℤ)) ∣ (∏ b ∈ B, b)

noncomputable def signedTau (A : Finset ℕ) (I : Finset ℤ) :=
  sInf {k : ℕ | ∃ B ⊆ I, signedAdmissible A B ∧ B.card = k}

/-- Each signed level cover is admissible for the product problem.
If zero is selected the target product vanishes. Otherwise absolute
values preserve valuations, counted with their original indices. -/
theorem signed_admissible_of_covers {A : Finset ℕ} {B : Finset ℤ} {M : ℕ}
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) (cov : signedCovers M A B) :
    signedAdmissible A B := by
  by_cases zero : (0 : ℤ) ∈ B
  · unfold signedAdmissible
    rw [prod_eq_zero (f := fun b : ℤ => b) zero rfl]
    exact dvd_zero _
  let absHom : ℤ →* ℕ := { toFun := Int.natAbs, map_one' := rfl, map_mul' := Int.natAbs_mul }
  have target : (∏ b ∈ B, b).natAbs = ∏ b ∈ B, b.natAbs := map_prod absHom id B
  have src : (∏ a ∈ A, (a : ℤ)).natAbs = ∏ a ∈ A, a := by
    rw [show (∏ a ∈ A, (a : ℤ)) = ((∏ a ∈ A, a : ℕ) : ℤ) by push_cast; rfl,
      Int.natAbs_natCast]
  unfold signedAdmissible
  rw [← Int.natAbs_dvd_natAbs,src,target]
  have pa (a : ℕ) (ha : a ∈ A) := (bounds a ha).1.ne'
  have pb (b : ℤ) (hb : b ∈ B) : b.natAbs ≠ 0 :=
    fun e => zero (Int.natAbs_eq_zero.mp e ▸ hb)
  apply (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr pa) (prod_ne_zero_iff.mpr pb)).mp
  intro p
  by_cases hp : p.Prime
  · let Ka := A.sup (fun a => a.factorization p)
    let Kb := B.sup (fun b => b.natAbs.factorization p)
    let K := max Ka Kb
    have sa (a) (ha : a ∈ A) : a.factorization p ≤ K :=
      (Finset.le_sup (f := fun a => a.factorization p) ha).trans (le_max_left Ka Kb)
    have sb (b) (hb : b ∈ B) : b.natAbs.factorization p ≤ K :=
      (Finset.le_sup (f := fun (b : ℤ) => b.natAbs.factorization p) hb).trans (le_max_right Ka Kb)
    rw [sum_levels A hp pa sa,sum_levels_map B Int.natAbs hp pb sb]
    apply sum_le_sum
    intro j hj
    by_cases small : p^j ≤ M
    · have h := cov p hp j (mem_Icc.mp hj).1 small
      have filters : B.filter (fun b => p^j ∣ b.natAbs) =
          B.filter (fun b => ((p^j : ℕ) : ℤ) ∣ b) := by
        apply filter_congr
        intro b _
        rw [← Int.natCast_dvd_natCast,Int.dvd_natAbs]
      rwa [filters]
    · have empty : A.filter (p^j ∣ ·) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro a ha d
        exact small ((Nat.le_of_dvd (bounds a ha).1 d).trans (bounds a ha).2)
      simp [countLevel,empty]
  · simp [Nat.factorization_eq_zero_of_non_prime _ hp]

/-- Comparison of the two objectives on all integer intervals. -/
theorem signedTau_le_signedH (A : Finset ℕ) (M : ℕ) (x : ℤ)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) :
    signedTau A (signedWindow x M) ≤ signedH M A (signedWindow x M) := by
  obtain ⟨s,transfer⟩ := signed_window_transport A M x
  let I := signedWindow x M
  obtain ⟨C,sub,cov,_⟩ := transfer (window s M) Finset.Subset.rfl (whole_window_covers s bounds)
  have nonempty : Set.Nonempty {k : ℕ | ∃ B ⊆ I, signedCovers M A B ∧ B.card = k} :=
    ⟨C.card,C,sub,cov,rfl⟩
  obtain ⟨B,bi,bc,card⟩ := Nat.sInf_mem nonempty
  exact Nat.sInf_le ⟨B,bi,signed_admissible_of_covers bounds bc,card⟩

/-- The uniform large-M saving for the product problem on all shifts. -/
theorem signedTau_largeM_asymptotic (ε : ℝ) (eps : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (A : Finset ℕ) (M : ℕ) (x : ℤ),
      N ≤ A.card →
      (∀ a ∈ A, 0 < a ∧ a ≤ M) →
      (A.card : ℝ)^(3/2+ε) ≤ M →
      (signedTau A (signedWindow x M) : ℝ) ≤ 2*A.card + 304*(A.card : ℝ)^(1-c) := by
  obtain ⟨c,cp,N,h⟩ := signedH_largeM_asymptotic ε eps
  exact ⟨c,cp,N,fun A M x size bounds large =>
    (by exact_mod_cast signedTau_le_signedH A M x bounds :
      (signedTau A (signedWindow x M) : ℝ) ≤ signedH M A (signedWindow x M)).trans
        (h A M x size bounds large)⟩

end Erdos708
