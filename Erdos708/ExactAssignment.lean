import Erdos708.WeightedCollisions
import Erdos708.DivisorGrowth

namespace Erdos708
open Finset

/-- Trimming each numerical label to its exact-list capacity retains the
minimum of the multiplicity and capacity, with the precise loss summed by type. -/
theorem trim_to_capacities {ι : Type*} [DecidableEq ι] (S : Finset ι) (label : ι → ℕ)
    (capacity : ℕ → ℕ) :
    ∃ U ⊆ S,
      (∀ h, (U.filter (fun i => label i = h)).card =
        min (S.filter (fun i => label i = h)).card (capacity h)) ∧
      (S \ U).card = ∑ h ∈ S.image label,
        ((S.filter (fun i => label i = h)).card - capacity h) := by
  classical
  let V := fun h => S.filter (fun i => label i = h)
  let N := fun h => min (V h).card (capacity h)
  choose T sub size using fun h => exists_subset_card_eq
    (s := V h) (n := N h) (min_le_left _ _)
  let U := (S.image label).biUnion T
  have us : U ⊆ S := by
    intro i hi
    obtain ⟨h,_,hit⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp (sub h hit)).1
  have fibre (h : ℕ) : U.filter (fun i => label i = h) = T h := by
    ext i
    constructor
    · intro hi
      obtain ⟨placed,eq⟩ := mem_filter.mp hi
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp placed
      have jEq := (mem_filter.mp (sub j hj)).2
      have same : j = h := jEq.symm.trans eq
      exact same ▸ hj
    · intro hi
      obtain ⟨hs,eq⟩ := mem_filter.mp (sub h hi)
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨h,mem_image.mpr ⟨i,hs,eq⟩,hi⟩,eq⟩
  refine ⟨U,us,fun h => by rw [fibre,size],?_⟩
  have maps (i : ι) (hi : i ∈ S \ U) : label i ∈ S.image label :=
    mem_image_of_mem label (mem_sdiff.mp hi).1
  have partition := sum_fiberwise_of_maps_to maps (fun _ => (1 : ℕ))
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at partition
  rw [← partition]
  apply sum_congr rfl
  intro h _
  have eq : (S \ U).filter (fun i => label i = h) = V h \ T h := by
    rw [← fibre h]
    ext i
    simp only [V,mem_filter,mem_sdiff]
    tauto
  rw [eq,card_sdiff (sub h),size]
  dsimp [N,V]
  omega

/-- Trimming each numerical label to its exact-list capacity retains the
minimum of the multiplicity and capacity, with the precise loss summed by type. -/
theorem trim_exact_lists {ι : Type*} [DecidableEq ι] (S : Finset ι) (label : ι → ℕ)
    (s M : ℕ) :
    ∃ U ⊆ S,
      (∀ h, (U.filter (fun i => label i = h)).card =
        min (S.filter (fun i => label i = h)).card (exactList s M h).card) ∧
      (S \ U).card = ∑ h ∈ S.image label,
        ((S.filter (fun i => label i = h)).card - (exactList s M h).card) :=
  trim_to_capacities S label (fun h => (exactList s M h).card)

/-- One can place every trimmed slot, injectively within each numerical
type, even though different types may still collide. -/
theorem assignment_of_list_capacity {ι : Type*} [DecidableEq ι] (U : Finset ι)
    (label : ι → ℕ) (lists : ℕ → Finset ℕ)
    (fits : ∀ h, (U.filter (fun i => label i = h)).card ≤ (lists h).card) :
    ∃ f : ι → ℕ, (∀ i ∈ U, f i ∈ lists (label i)) ∧
      ∀ h, Set.InjOn f (↑(U.filter (fun i => label i = h)) : Set ι) := by
  let V := fun h => U.filter (fun i => label i = h)
  have placement (h : ℕ) := greedy_placement (V h) (fun _ => lists h)
    (fun i _ => fits h)
  choose g inj placed using placement
  refine ⟨fun i => g (label i) i,?_,?_⟩
  · intro i hi
    exact placed (label i) i (mem_filter.mpr ⟨hi,rfl⟩)
  · intro h i hi j hj eq
    have ih := (mem_filter.mp hi).2
    have jh := (mem_filter.mp hj).2
    change g (label i) i = g (label j) j at eq
    rw [ih,jh] at eq
    exact inj h hi hj eq

/-- One can place every trimmed slot, injectively within each numerical
type, even though different types may still collide. -/
theorem assignment_of_exact_capacity {ι : Type*} [DecidableEq ι] (U : Finset ι)
    (label : ι → ℕ) (s M : ℕ)
    (fits : ∀ h, (U.filter (fun i => label i = h)).card ≤ (exactList s M h).card) :
    ∃ f : ι → ℕ, (∀ i ∈ U, f i ∈ exactList s M (label i)) ∧
      ∀ h, Set.InjOn f (↑(U.filter (fun i => label i = h)) : Set ι) :=
  assignment_of_list_capacity U label (exactList s M) fits

/-- A nontrivial numeric label occurs at most once in each row. Projecting
its slots onto their source rows proves the required frequency bound. -/
theorem slot_multiplicity_le_frequency {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (S : Finset (ℕ × Bool)) (sub : S ⊆ A ×ˢ (univ : Finset Bool))
    (h : ℕ) (large : 1 < h) :
    ((S.filter (fun i => (if i.2 then slots.left i.1 else slots.right i.1) = h)).card) ≤
      unitaryFrequency A h := by
  let label := fun i : ℕ × Bool => if i.2 then slots.left i.1 else slots.right i.1
  change (S.filter (fun i => label i = h)).card ≤ _
  apply card_le_card_of_injOn Prod.fst
  · intro i hi
    obtain ⟨is,eq⟩ := mem_filter.mp hi
    have row := (mem_product.mp (sub is)).1
    have apos := (bounds i.1 row).1
    have cop := slots.coprime i.1 row
    have product := slots.product i.1 row
    have u (d e : ℕ) (mul : d*e = i.1) (c : d.Coprime e) : Unitary d i.1 := by
      have div : d ∣ i.1 := ⟨e,mul.symm⟩
      have dpos := Nat.pos_of_dvd_of_pos div apos
      exact ⟨div,by rw [Nat.div_eq_of_eq_mul_right dpos mul.symm]; exact c⟩
    have whole : Unitary (label i) i.1 := by
      cases flag : i.2
      · simpa [label,flag] using u _ _ ((Nat.mul_comm _ _).trans product) cop.symm
      · simpa [label,flag] using u _ _ product cop
    exact mem_filter.mpr ⟨row,eq ▸ whole⟩
  · rintro ⟨a,i⟩ hi ⟨b,j⟩ hj eq
    change a = b at eq
    subst b
    have row := (mem_product.mp (sub (mem_filter.mp hi).1)).1
    have cop := slots.coprime a row
    have le := (mem_filter.mp hi).2
    have ri := (mem_filter.mp hj).2
    cases i <;> cases j <;> try rfl
    all_goals
      simp only [label, Bool.false_eq_true, if_false, if_true] at le ri
      rw [le,ri] at cop
      have one : h = 1 := by simpa [Nat.Coprime] using cop
      omega

/-- Each nontrivial label in the actual slot construction loses at most
the exact inclusion-exclusion error when moved to the shifted window. -/
theorem slot_overflow_le {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (S : Finset (ℕ × Bool)) (sub : S ⊆ A ×ˢ (univ : Finset Bool))
    (s h : ℕ) (large : 1 < h) :
    (S.filter (fun i => (if i.2 then slots.left i.1 else slots.right i.1) = h)).card -
      (exactList s M h).card ≤ 2^h.primeFactors.card := by
  apply exactList_overflow A s M h _ (by omega)
  · intro a ha
    exact mem_Ioc.mpr ⟨(bounds a ha).1, by simpa using (bounds a ha).2⟩
  · exact slot_multiplicity_le_frequency slots bounds S sub h large

/-- Trim mixed slots for a supplied capacity and a uniform per-type
bound on overflow. -/
theorem trim_mixed_slots_from_capacities {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (capacity : ℕ → ℕ) (err minSize : ℕ) :
    let S := A ×ˢ (univ : Finset Bool)
    let label := fun i : ℕ × Bool => if i.2 then slots.left i.1 else slots.right i.1
    let T := S.filter (fun i => 2 ≤ (label i).primeFactors.card)
    (∀ i ∈ T, minSize ≤ capacity (label i)) →
    (∀ h ∈ T.image label, (T.filter (fun i => label i = h)).card - capacity h ≤ err) →
    ∃ U ⊆ T,
      (∀ h, (U.filter (fun i => label i = h)).card ≤ capacity h) ∧
      minSize*(T \ U).card ≤ (2*A.card)*err := by
  dsimp only
  intro sizes excess
  let S := A ×ˢ (univ : Finset Bool)
  let label := fun i : ℕ × Bool => if i.2 then slots.left i.1 else slots.right i.1
  let T := S.filter (fun i => 2 ≤ (label i).primeFactors.card)
  obtain ⟨U,sub,fit,loss⟩ := trim_to_capacities T label capacity
  refine ⟨U,sub,fun h => (fit h).trans_le (min_le_right _ _),?_⟩
  let f := fun h => (T.filter (fun i => label i = h)).card
  have minCap (h : ℕ) (hh : h ∈ T.image label) : minSize ≤ capacity h := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
    exact sizes i hi
  have total : (∑ h ∈ T.image label, f h) ≤ 2*A.card := by
    have part := sum_fiberwise_of_maps_to (s := T) (t := T.image label)
      (g := label) (fun _ hi => mem_image_of_mem label hi) (fun _ => (1 : ℕ))
    simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at part
    change (∑ h ∈ T.image label, f h) = T.card at part
    rw [part, ← show S.card = 2*A.card by simp [S,Nat.mul_comm]]
    exact card_filter_le _ _
  rw [loss]
  exact total_overflow_bound (T.image label) capacity f
    minSize err (2*A.card) minCap (fun h hh => excess h hh) total

/-- Uniformly bound the number of mixed slots dropped for overflow, on
the actual extracted labels. Both the exact loss and the capacity
constraints survive the construction. -/
theorem trim_mixed_slots {A : Finset ℕ} {M W : ℕ} (slots : ExtractedSlots A M W)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) (s B minSize : ℕ) :
    let S := A ×ˢ (univ : Finset Bool)
    let label := fun i : ℕ × Bool => if i.2 then slots.left i.1 else slots.right i.1
    let T := S.filter (fun i => 2 ≤ (label i).primeFactors.card)
    (∀ i ∈ T, (label i).divisors.card ≤ B ∧ minSize ≤ (exactList s M (label i)).card) →
    ∃ U ⊆ T,
      (∀ h, (U.filter (fun i => label i = h)).card ≤ (exactList s M h).card) ∧
      minSize*(T \ U).card ≤ (2*A.card)*B := by
  dsimp only
  intro lists
  let S := A ×ˢ (univ : Finset Bool)
  let label := fun i : ℕ × Bool => if i.2 then slots.left i.1 else slots.right i.1
  let T := S.filter (fun i => 2 ≤ (label i).primeFactors.card)
  refine trim_mixed_slots_from_capacities slots (fun h => (exactList s M h).card)
    B minSize (fun i hi => (lists i hi).2) ?_
  intro h hh
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
  have mixed : 2 ≤ (label i).primeFactors.card := (mem_filter.mp hi).2
  have nt : 1 < label i := by
    by_contra no
    have zeroOrOne : label i = 0 ∨ label i = 1 := by omega
    rcases zeroOrOne with hz | ho
    · simp [hz] at mixed
    · simp [ho] at mixed
  exact (slot_overflow_le slots bounds T (filter_subset _ _) s (label i) nt).trans
    ((pow_prime_support_le_divisor_count _ (by omega)).trans (lists i hi).1)

/-- For distinct types, the coincidence mass in the product of two
uniform injection spaces is the intersection ratio of their target lists.
The two equal-fibre hypotheses are supplied by embedding_marginal_card. -/
theorem product_collision_mass {α β γ : Type*} [DecidableEq γ]
    (X : Finset α) (Y : Finset β) (U V : Finset γ) (f : α → γ) (g : β → γ)
    (fx : ∀ x ∈ X, f x ∈ U) (gy : ∀ y ∈ Y, g y ∈ V)
    (uniformX : ∀ z ∈ U, (X.filter (fun x => f x = z)).card * U.card = X.card)
    (uniformY : ∀ z ∈ V, (Y.filter (fun y => g y = z)).card * V.card = Y.card) :
    (((X ×ˢ Y).filter (fun xy => f xy.1 = g xy.2)).card * (U.card*V.card)) =
      (U ∩ V).card * (X.card*Y.card) := by
  let Z := (X ×ˢ Y).filter (fun xy => f xy.1 = g xy.2)
  have covers (xy : α × β) (mem : xy ∈ Z) : f xy.1 ∈ U ∩ V := by
    obtain ⟨prod,same⟩ := mem_filter.mp mem
    obtain ⟨x,y⟩ := mem_product.mp prod
    exact mem_inter.mpr ⟨fx _ x,same.symm ▸ gy _ y⟩
  have partition := sum_fiberwise_of_maps_to covers (fun _ => (1 : ℕ))
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at partition
  change Z.card * _ = _
  rw [← partition, sum_mul]
  have buckets (z : γ) :
      Z.filter (fun xy => f xy.1 = z) =
        (X.filter (fun x => f x = z)) ×ˢ (Y.filter (fun y => g y = z)) := by
    ext xy
    simp only [Z,mem_filter,mem_product]
    constructor
    · rintro ⟨⟨⟨x,y⟩,same⟩,val⟩
      exact ⟨⟨x,val⟩,⟨y,same.symm.trans val⟩⟩
    · rintro ⟨⟨x,xv⟩,⟨y,yv⟩⟩
      exact ⟨⟨⟨x,y⟩,xv.trans yv.symm⟩,xv⟩
  calc
    _ = ∑ z ∈ U ∩ V, X.card*Y.card := by
      apply sum_congr rfl
      intro z hz
      have ⟨uz,vz⟩ := mem_inter.mp hz
      rw [buckets, card_product]
      calc
        _ = ((X.filter (fun x => f x = z)).card * U.card) *
            ((Y.filter (fun y => g y = z)).card * V.card) := by ac_rfl
        _ = _ := by rw [uniformX z uz,uniformY z vz]
    _ = _ := by simp

end Erdos708
