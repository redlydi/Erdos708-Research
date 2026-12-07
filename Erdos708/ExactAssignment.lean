import Erdos708.WeightedCollisions

namespace Erdos708
open Finset

/-- Trimming each numerical label to its exact-list capacity retains the
minimum of the multiplicity and capacity, with the precise loss summed by type. -/
theorem trim_exact_lists {ι : Type*} [DecidableEq ι] (S : Finset ι) (label : ι → ℕ)
    (s M : ℕ) :
    ∃ U ⊆ S,
      (∀ h, (U.filter (fun i => label i = h)).card =
        min (S.filter (fun i => label i = h)).card (exactList s M h).card) ∧
      (S \ U).card = ∑ h ∈ S.image label,
        ((S.filter (fun i => label i = h)).card - (exactList s M h).card) := by
  classical
  let V := fun h => S.filter (fun i => label i = h)
  let N := fun h => min (V h).card (exactList s M h).card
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

/-- One can place every trimmed slot, injectively within each numerical
type, even though different types may still collide. -/
theorem assignment_of_exact_capacity {ι : Type*} [DecidableEq ι] (U : Finset ι)
    (label : ι → ℕ) (s M : ℕ)
    (fits : ∀ h, (U.filter (fun i => label i = h)).card ≤ (exactList s M h).card) :
    ∃ f : ι → ℕ, (∀ i ∈ U, f i ∈ exactList s M (label i)) ∧
      ∀ h, Set.InjOn f (↑(U.filter (fun i => label i = h)) : Set ι) := by
  let V := fun h => U.filter (fun i => label i = h)
  have placement (h : ℕ) := greedy_placement (V h) (fun _ => exactList s M h)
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

end Erdos708
