import Erdos708.SemiprimeReserve
import Erdos708.GroupedHall

namespace Erdos708
open Finset

set_option maxHeartbeats 2500000 in
/-- REPORT §1. Joint placement for arbitrary cofactor groups with a
bounded reserve. The divisors may intersect in any way. -/
theorem bounded_cofactor_placement (k h : ℕ) :
    ∃ N : ℕ, ∀ (A F : Finset ℕ) (s M : ℕ) (d p r : ℕ → ℕ),
      (A.image d).card ≤ k → F.card ≤ h →
      (∀ a ∈ A, 0 < d a ∧ N ≤ M / d a) →
      (∀ a ∈ A, (p a).Prime ∧ (r a).Prime ∧ p a ≤ r a) →
      (∀ a ∈ A, a = (p a*r a)*d a ∧ a ≤ M) →
      ∃ f : A → ℕ, Function.Injective f ∧
        ∀ i, f i ∈ window s M ∧ f i ∉ F ∧ p i.val*d i.val ∣ f i := by
  classical
  obtain ⟨N,expand⟩ := semiprime_reserved_expansion (k+1) h
  refine ⟨N,?_⟩
  intro A F s M d p r groups reserve large primes source
  let V := fun i : A => ((window s M).filter (p i.val*d i.val ∣ ·)) \ F
  have localBound (c : ℕ) (T : Finset A) (same : ∀ i ∈ T, d i.val = c) :
      (k+1)*T.card ≤ (T.biUnion V).card := by
    by_cases ne : T.Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp ne]
    obtain ⟨j,hj⟩ := ne
    have hc : 0 < c ∧ N ≤ M/c := by rw [← same j hj]; exact large _ j.property
    let pair := fun i : A => (p i.val,r i.val)
    let U := T.image pair
    have eq (i : A) (hi : i ∈ T) : i.val = (pair i).1*(pair i).2*c := by
      rw [← same i hi]
      exact (source _ i.property).1
    have inj : Set.InjOn pair T := by
      intro a ha b hb e
      apply Subtype.ext
      exact (eq a ha).trans ((congrArg (fun z : ℕ×ℕ => z.1*z.2*c) e).trans (eq b hb).symm)
    have data (z : ℕ×ℕ) (hz : z ∈ U) :
        z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.1*z.2 ≤ M/c := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      obtain ⟨pp,rp,le⟩ := primes _ i.property
      exact ⟨pp,rp,le,(Nat.le_div_iff_mul_le hc.1).mpr
        ((eq i hi).symm.le.trans (source _ i.property).2)⟩
    let forbidden := F.image (fun b => b/c)
    have bound := (expand (M/c) (s/c) U forbidden hc.2 (card_image_le.trans reserve)
      ⟨pair j,mem_image_of_mem pair hj⟩ (fun z hz => ⟨(data z hz).1,(data z hz).2.1⟩)
      (fun z hz => (data z hz).2.2.1) (fun z hz => (data z hz).2.2.2)).2
    rw [show U.card = T.card from card_image_of_injOn inj] at bound
    refine bound.trans ?_
    apply card_le_card_of_injOn (fun x => x*c)
    · intro x hx
      obtain ⟨hs,free⟩ := mem_sdiff.mp hx
      obtain ⟨z,hz,hz'⟩ := mem_biUnion.mp hs
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      obtain ⟨hw,dv⟩ := mem_filter.mp hz'
      obtain ⟨lo,up⟩ := mem_Ioc.mp hw
      refine mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨(Nat.div_lt_iff_lt_mul hc.1).mp lo,?_⟩,?_⟩,?_⟩⟩
      · refine (Nat.mul_le_mul_right c up).trans ?_
        rw [add_mul]
        exact Nat.add_le_add (Nat.div_mul_le_self s c) (Nat.div_mul_le_self M c)
      · rw [same i hi]
        exact mul_dvd_mul_right dv c
      · intro bad
        exact free (mem_image.mpr ⟨x*c,bad,Nat.mul_div_cancel x hc.1⟩)
    · intro x _ y _ e
      exact Nat.eq_of_mul_eq_mul_right hc.1 e
  have hall (T : Finset A) : T.card ≤ (T.biUnion V).card := by
    let D := A.image d
    let g := fun i : A => d i.val
    have inside : T.toSet.MapsTo g D := fun i _ => mem_image_of_mem d i.property
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
    rw [card_eq_sum_card_fiberwise inside,mul_sum]
    calc
      _ ≤ ∑ _c ∈ D, (T.biUnion V).card := by
        apply sum_le_sum
        intro c _
        refine (localBound c (T.filter (fun i => g i = c))
          (fun i hi => (mem_filter.mp hi).2)).trans (card_le_card ?_)
        intro x hx
        obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
        exact mem_biUnion.mpr ⟨i,(mem_filter.mp hi).1,hx⟩
      _ = D.card * (T.biUnion V).card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (groups.trans (Nat.le_succ k))
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' V).mp hall
  refine ⟨f,inj,fun i => ?_⟩
  obtain ⟨h1,h2⟩ := mem_sdiff.mp (hf i)
  exact ⟨(mem_filter.mp h1).1,h2,(mem_filter.mp h1).2⟩

end Erdos708
