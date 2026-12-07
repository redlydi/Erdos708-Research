import Erdos708.ExactAssignment

namespace Erdos708
open Finset

abbrev Slot := ℕ × Bool

def slotLabel {A : Finset ℕ} {M W : ℕ} (slots : ExtractedSlots A M W) (i : Slot) : ℕ :=
  if i.2 then slots.left i.1 else slots.right i.1

def compatibleLabels (h k : ℕ) : Prop :=
  ∀ p ∈ h.primeFactors, p ∈ k.primeFactors → h.factorization p = k.factorization p

instance (h k : ℕ) : Decidable (compatibleLabels h k) :=
  inferInstanceAs (Decidable (∀ p ∈ h.primeFactors,
    p ∈ k.primeFactors → h.factorization p = k.factorization p))

def relevantLabels (h k : ℕ) : Prop :=
  h ≠ k ∧ 1 < h.gcd k ∧ compatibleLabels h k

instance (h k : ℕ) : Decidable (relevantLabels h k) :=
  inferInstanceAs (Decidable (h ≠ k ∧ 1 < h.gcd k ∧ compatibleLabels h k))

def compatiblePairs (U : Finset Slot) (label : Slot → ℕ) : Finset (Slot × Slot) :=
  (U ×ˢ U).filter (fun ij => relevantLabels (label ij.1) (label ij.2))

/-- Under uniform sampling from a finite dependent product, a condition
depending on just two distinct coordinates has its two-coordinate frequency. -/
theorem dependent_pair_count {I : Type*} [Fintype I] [DecidableEq I]
    (F : I → Type*) [∀ i, Fintype (F i)]
    (i j : I) (different : j ≠ i) (P : F i → F j → Prop) [DecidableRel P] :
    ((univ : Finset (∀ a, F a)).filter (fun w => P (w i) (w j))).card *
      (Fintype.card (F i) * Fintype.card (F j)) =
      ((univ : Finset (F i × F j)).filter (fun ab => P ab.1 ab.2)).card *
        Fintype.card (∀ a, F a) := by
  classical
  let R := {k : I // k ≠ i}
  let j' : R := ⟨j,different⟩
  let Tail := ∀ k : {k : R // k ≠ j'}, F k.val.val
  let split : (∀ a, F a) ≃ (F i × F j) × Tail :=
    (Equiv.piSplitAt i F).trans ((Equiv.prodCongr (Equiv.refl _)
      (Equiv.piSplitAt j' (fun k : R => F k.val))).trans (Equiv.prodAssoc _ _ _).symm)
  let A := (univ : Finset (F i × F j)).filter (fun ab => P ab.1 ab.2)
  have reduced : ((univ : Finset (∀ a, F a)).filter (fun w => P (w i) (w j))).card =
      A.card * Fintype.card Tail := by
    rw [← card_univ (α := Tail), ← card_product]
    apply card_bij (fun w _ => split w)
    · intro w hw
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩,mem_univ _⟩
    · intro a _ b _ eq
      exact split.injective eq
    · intro a ha
      have hp := (mem_filter.mp (mem_product.mp ha).1).2
      refine ⟨split.symm a,mem_filter.mpr ⟨mem_univ _,?_⟩,split.apply_symm_apply a⟩
      change P (split (split.symm a)).1.1 (split (split.symm a)).1.2
      rwa [split.apply_symm_apply]
  have total := Fintype.card_congr split
  rw [Fintype.card_prod,Fintype.card_prod] at total
  rw [reduced,total]
  change A.card * Fintype.card Tail * _ = _
  ac_rfl

open scoped Classical in
/-- Uniform per-type scramblings yield a valid exact-list assignment for
every outcome, and the expected conflict budget is the sum of the
intersection ratios over pairs of distinct compatible labels. -/
theorem H_le_supported_list_ratios {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (s r : ℕ)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (lists : ℕ → Finset ℕ) (valid : ∀ h, lists h ⊆ exactList s M h)
    (U : Finset (ℕ × Bool)) (sub : U ⊆ A ×ˢ (univ : Finset Bool)) :
    let S := A ×ˢ (univ : Finset Bool)
    let label := fun i : ℕ × Bool => if i.2 then slots.left i.1 else slots.right i.1
    let P := compatiblePairs U label
    (∀ i ∈ S, (label i).primeFactors.card ≤ r) →
    (∀ h, (U.filter (fun i => label i = h)).card ≤ (lists h).card) →
    (H M A (window s M) : ℝ) ≤
      2*A.card + ((((S \ U).filter (fun i => 2 ≤ (label i).primeFactors.card)).card : ℝ)
        + 2*(∑ ij ∈ P, ((lists (label ij.1) ∩ lists (label ij.2)).card : ℝ) /
          ((lists (label ij.1)).card * (lists (label ij.2)).card)))*r := by
  classical
  dsimp only
  intro rank fits
  let label := fun i : ℕ × Bool => if i.2 then slots.left i.1 else slots.right i.1
  let P := compatiblePairs U label
  obtain ⟨base,into,inj⟩ := assignment_of_list_capacity U label lists fits
  let I := {h // h ∈ U.image label}
  let Target := fun h : I => {v // v ∈ lists h.val}
  let F := fun h : I => Target h ↪ Target h
  letI (h : I) : Fintype (F h) := Fintype.ofFinite _
  let Ω := ∀ h : I, F h
  have outcome : Nonempty Ω := ⟨fun _ => Function.Embedding.refl _⟩
  letI : Nonempty Ω := outcome
  let typeOf (i : ℕ × Bool) (hi : i ∈ U) : I := ⟨label i,mem_image_of_mem label hi⟩
  let input (i : ℕ × Bool) (hi : i ∈ U) : Target (typeOf i hi) := ⟨base i,into i hi⟩
  let point (ω : Ω) (i : ℕ × Bool) :=
    if hi : i ∈ U then ((ω (typeOf i hi)) (input i hi)).val else 0
  have pl (ω : Ω) (i) (hi : i ∈ U) : point ω i ∈ lists (label i) := by
    simpa only [point,dif_pos hi] using ((ω (typeOf i hi)) (input i hi)).property
  have point_as (ω : Ω) (i) (hi : i ∈ U) (h : I) (same : label i = h.val)
      (b : Target h) (bi : b.val = base i) : point ω i = (ω h b).val := by
    have eq : h = typeOf i hi := Subtype.ext same.symm
    subst h
    have eq : b = input i hi := Subtype.ext bi
    subst b
    simp [point,hi]
  have distinct (ω : Ω) (i j) (hi : i ∈ U) (hj : j ∈ U)
      (same : label i = label j) (eq : point ω i = point ω j) : i = j := by
    let x := input i hi
    let y : Target (typeOf i hi) := ⟨base j,by change base j ∈ lists (label i); rw [same]; exact into j hj⟩
    rw [point_as ω i hi (typeOf i hi) rfl x rfl,
      point_as ω j hj (typeOf i hi) same.symm y rfl] at eq
    have beq := congrArg Subtype.val ((ω (typeOf i hi)).injective (Subtype.ext eq))
    exact inj (label i) (mem_filter.mpr ⟨hi,rfl⟩) (mem_filter.mpr ⟨hj,same.symm⟩) beq
  have pair_ratio (i j) (hi : i ∈ U) (hj : j ∈ U) (diff : label i ≠ label j) :
      (((univ : Finset Ω).filter (fun ω => point ω i = point ω j)).card : ℝ) /
        Fintype.card Ω =
        (((lists (label i) ∩ lists (label j)).card : ℝ) /
          ((lists (label i)).card * (lists (label j)).card)) := by
    let x := typeOf i hi
    let y := typeOf j hj
    let X := lists (label i)
    let Y := lists (label j)
    let f := fun u : F x => (u (input i hi)).val
    let g := fun v : F y => (v (input j hj)).val
    have ne : y ≠ x := fun e => diff (congrArg Subtype.val e.symm)
    have countX : Fintype.card (Target x) = X.card := Fintype.card_coe _
    have countY : Fintype.card (Target y) = Y.card := Fintype.card_coe _
    have unifX (b) (hb : b ∈ X) :
        ((univ : Finset (F x)).filter (fun v => f v = b)).card * X.card = Fintype.card (F x) := by
      rw [← countX]
      simpa only [Subtype.ext_iff, f] using
        (embedding_marginal_card (input i hi) (⟨b,hb⟩ : Target x))
    have unifY (b) (hb : b ∈ Y) :
        ((univ : Finset (F y)).filter (fun v => g v = b)).card * Y.card = Fintype.card (F y) := by
      rw [← countY]
      simpa only [Subtype.ext_iff, g] using
        (embedding_marginal_card (input j hj) (⟨b,hb⟩ : Target y))
    have prodEq := product_collision_mass (univ : Finset (F x)) (univ : Finset (F y)) X Y f g
      (fun a _ => (a (input i hi)).property) (fun b _ => (b (input j hj)).property)
      (by simpa only [card_univ] using unifX) (by simpa only [card_univ] using unifY)
    have countEq := dependent_pair_count F x y ne (fun a b => f a = g b)
    have finPos : 0 < Fintype.card (F x) * Fintype.card (F y) :=
      Nat.mul_pos (@Fintype.card_pos _ _ ⟨Function.Embedding.refl _⟩)
        (@Fintype.card_pos _ _ ⟨Function.Embedding.refl _⟩)
    simp only [univ_product_univ, card_univ] at prodEq
    have counts : ((univ : Finset Ω).filter (fun ω => point ω i = point ω j)).card *
        (Fintype.card (F x) * Fintype.card (F y)) =
        ((univ : Finset (F x × F y)).filter (fun ab => f ab.1 = g ab.2)).card *
          Fintype.card Ω := by
      simpa only [f,g,point,dif_pos hi,dif_pos hj] using countEq
    change (((univ : Finset Ω).filter (fun ω => point ω i = point ω j)).card : ℝ)
      / Fintype.card Ω = ((X ∩ Y).card : ℝ)/(X.card*Y.card)
    have xp : 0 < X.card := card_pos.mpr ⟨base i,into i hi⟩
    have yp : 0 < Y.card := card_pos.mpr ⟨base j,into j hj⟩
    have totalPos : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    apply (div_eq_div_iff totalPos.ne' (by positivity)).mpr
    have cross : ((univ : Finset Ω).filter (fun ω => point ω i = point ω j)).card *
        (X.card*Y.card) = (X ∩ Y).card * Fintype.card Ω := by
      apply Nat.eq_of_mul_eq_mul_right finPos
      let S := Fintype.card (F x) * Fintype.card (F y)
      let C := ((univ : Finset Ω).filter (fun ω => point ω i = point ω j)).card
      let D := ((univ : Finset (F x × F y)).filter (fun ab => f ab.1 = g ab.2)).card
      change C * (X.card*Y.card) * S = (X ∩ Y).card * Fintype.card Ω * S
      calc
        _ = (C*S)*(X.card*Y.card) := by ac_rfl
        _ = (D*Fintype.card Ω)*(X.card*Y.card) := by rw [show C*S = _ from counts]
        _ = (D*(X.card*Y.card))*Fintype.card Ω := by ac_rfl
        _ = _ := by rw [show D*(X.card*Y.card) = (X ∩ Y).card*S from prodEq]; ac_rfl
    exact_mod_cast cross
  let prob : ℝ := (Fintype.card Ω : ℝ)⁻¹
  have positive : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  refine H_le_expected_assignment_cost slots s r bounds U point sub univ
    Finset.univ_nonempty (fun _ => prob) (fun _ _ => inv_nonneg.mpr positive.le) ?_ _ ?_ rank ?_
  · simp [prob, nsmul_eq_mul, ne_of_gt positive]
  · intro f _ i hi
    have h := mem_filter.mp (valid _ (pl f i hi))
    exact ⟨h.1,h.2.1⟩
  · let ratio := fun ij : (ℕ × Bool) × (ℕ × Bool) =>
      (((lists (label ij.1) ∩ lists (label ij.2)).card : ℝ) /
        ((lists (label ij.1)).card * (lists (label ij.2)).card))
    change _ ≤ ∑ ij ∈ P, ratio ij
    unfold P compatiblePairs
    rw [sum_filter]
    apply sum_le_sum
    intro ij hprod
    obtain ⟨hi,hj⟩ := mem_product.mp hprod
    change (∑ ω : Ω, if ij.1 ≠ ij.2 ∧ point ω ij.1 = point ω ij.2 ∧
        1 < (label ij.1).gcd (label ij.2) then prob else 0) ≤ _
    by_cases relevant : relevantLabels (label ij.1) (label ij.2)
    · have diff : ij.1 ≠ ij.2 := fun e => relevant.1 (congrArg label e)
      rw [if_pos relevant]
      simp only [show (ij.1 ≠ ij.2) = True from propext (iff_true_intro diff), true_and, relevant.2.1, and_true]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact (by simpa only [prob,div_eq_mul_inv,ratio] using
        (pair_ratio _ _ hi hj relevant.1).le)
    · rw [if_neg relevant]
      apply le_of_eq
      apply sum_eq_zero
      intro ω _
      rw [if_neg]
      intro clash
      obtain ⟨ne,same,gcd⟩ := clash
      apply relevant
      refine ⟨fun e => ne (distinct ω _ _ hi hj e same),gcd,?_⟩
      intro p ph pk
      apply Classical.byContradiction
      intro inequ
      have lh := (mem_filter.mp (valid _ (pl ω _ hi))).2
      have lk := (mem_filter.mp (valid _ (pl ω _ hj))).2
      rw [← same] at lk
      exact incompatible_unitary_requirements ph pk inequ lh.1 lk.1 ⟨lh.2,lk.2⟩

open scoped Classical in
/-- Uniform per-type scramblings yield a valid exact-list assignment for
every outcome, and the expected conflict budget is the sum of the
intersection ratios over pairs of distinct compatible labels. -/
theorem H_le_exact_list_ratios {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (s r : ℕ)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (U : Finset (ℕ × Bool)) (sub : U ⊆ A ×ˢ (univ : Finset Bool)) :
    let S := A ×ˢ (univ : Finset Bool)
    let label := fun i : ℕ × Bool => if i.2 then slots.left i.1 else slots.right i.1
    let P := compatiblePairs U label
    (∀ i ∈ S, (label i).primeFactors.card ≤ r) →
    (∀ h, (U.filter (fun i => label i = h)).card ≤ (exactList s M h).card) →
    (H M A (window s M) : ℝ) ≤
      2*A.card + ((((S \ U).filter (fun i => 2 ≤ (label i).primeFactors.card)).card : ℝ)
        + 2*(∑ ij ∈ P, ((exactList s M (label ij.1) ∩ exactList s M (label ij.2)).card : ℝ) /
          ((exactList s M (label ij.1)).card * (exactList s M (label ij.2)).card)))*r :=
  H_le_supported_list_ratios slots s r bounds (exactList s M) (fun _ => Subset.rfl) U sub

end Erdos708
