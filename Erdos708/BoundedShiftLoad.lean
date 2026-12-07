import Erdos708.LargeM
import Mathlib.Tactic.Ring

namespace Erdos708
open Finset

def additionalFrequency {A : Finset ℕ} {M W : ℕ} (slots : ExtractedSlots A M W)
    (U : Finset Slot) (h : ℕ) :=
  (U.filter (fun i => additionalSlot slots i ∧ slotLabel slots i = h)).card

/-- At each numerical cofactor, charge at most one slot to each extracted
group. The group's heaviness pays the product of cofactor and frequency. -/
theorem additional_frequency_budget {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (U : Finset Slot) (sub : U ⊆ A ×ˢ (univ : Finset Bool))
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) (h : ℕ) :
    W * (h * additionalFrequency slots U h) ≤ M*A.card := by
  let V := U.filter (fun i => additionalSlot slots i ∧ slotLabel slots i = h)
  let d := fun i : Slot => (slots.main i.1).getD 0
  let D := V.image d
  let B := fun z => A.filter (fun a => slots.main a = some z)
  have detail (i : Slot) (hi : i ∈ V) :
      i.1 ∈ A ∧ i.2 = false ∧ slots.main i.1 = some (d i) ∧ h*d i = i.1 := by
    obtain ⟨mem,⟨flag,none⟩,eq⟩ := mem_filter.mp hi
    have row := (mem_product.mp (sub mem)).1
    have someD : slots.main i.1 = some (d i) := by
      cases hm : slots.main i.1 <;> simp_all [d]
    have left := (slots.extracted i.1 row _ someD).1
    have right := (slots.extracted i.1 row _ someD).2.1
    have div : d i ∣ i.1 := by
      rw [← left]
      exact ⟨slots.right i.1,(slots.product i.1 row).symm⟩
    exact ⟨row,flag,someD,by
      have e : i.1/d i = h := by simpa [slotLabel, flag,right] using eq
      rw [← e,Nat.div_mul_cancel div]⟩
  have inj : Set.InjOn d (↑V : Set Slot) := by
    intro i hi j hj eq
    obtain ⟨_,iflag,_,ix⟩ := detail i hi
    obtain ⟨_,jflag,_,jx⟩ := detail j hj
    exact Prod.ext (ix.symm.trans ((congrArg (h*·) eq).trans jx)) (iflag.trans jflag.symm)
  have localBudget (z : ℕ) (hz : z ∈ D) : W*h ≤ M*(B z).card := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨row,_,hm,eq⟩ := detail i hi
    have heavy := slots.group_heavy (d i) ⟨i.1,mem_filter.mpr ⟨row,hm⟩⟩
    calc
      _ ≤ (d i*(B (d i)).card)*h := Nat.mul_le_mul_right h heavy
      _ = (h*d i)*(B (d i)).card := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (eq ▸ (bounds i.1 row).2)
  have count : (∑ z ∈ D, (B z).card) ≤ A.card := by
    have e (z : ℕ) : (B z).card = ∑ _ ∈ B z, (1 : ℕ) := by simp
    simp_rw [e]
    have h := sum_fiberwise_eq_sum_filter A (D.image some) slots.main (fun _ => (1 : ℕ))
    rw [sum_image (fun _ _ _ _ eq => Option.some.inj eq)] at h
    change (∑ z ∈ D, ∑ _ ∈ B z, 1) = _ at h
    rw [h]
    simpa using card_filter_le A (fun a => slots.main a ∈ D.image some)
  change W*(h*V.card) ≤ _
  rw [← card_image_of_injOn inj]
  change W*(h*D.card) ≤ _
  calc
    _ = ∑ _ ∈ D, W*h := by simp [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
    _ ≤ ∑ z ∈ D, M*(B z).card := sum_le_sum localBudget
    _ = M*(∑ z ∈ D, (B z).card) := (mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ count

/-- Expected extra-label load at a fixed positive target. The target's
divisor count, rather than a bound on pairwise lcms, pays this part. -/
theorem additional_point_load {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (U : Finset Slot) (sub : U ⊆ A ×ˢ (univ : Finset Bool))
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (s b : ℕ) (c : ℝ) (mp : 0 < M) (wp : 0 < W) (cp : 0 < c)
    (lists : ∀ h, 0 < additionalFrequency slots U h → 0 < h →
      c*((M : ℝ)/h) ≤ (exactList s M h).card) :
    (∑ h ∈ b.divisors, (additionalFrequency slots U h : ℝ)/(exactList s M h).card) ≤
      (b.divisors.card : ℝ) * ((A.card : ℝ)/(c*W)) := by
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro h hd
  let μ := additionalFrequency slots U h
  have hr : (0 : ℝ) < h := by exact_mod_cast Nat.pos_of_mem_divisors hd
  have mr : (0 : ℝ) < M := by exact_mod_cast mp
  have wr : (0 : ℝ) < W := by exact_mod_cast wp
  by_cases zero : μ = 0
  · simp [μ,zero]
    exact div_nonneg (by positivity) (by positivity)
  have lower := lists h (Nat.pos_of_ne_zero zero) (Nat.pos_of_mem_divisors hd)
  have budget := additional_frequency_budget slots U sub bounds h
  have castBudget : (W : ℝ)*((h : ℝ)*μ) ≤ M*(A.card : ℝ) := by
    exact_mod_cast budget
  calc
    _ ≤ (μ : ℝ)/(c*((M : ℝ)/h)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) lower
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [show (μ : ℝ)*(c*(W : ℝ)) = (c/(h : ℝ))*((W : ℝ)*((h : ℝ)*μ)) by
        field_simp [hr.ne']; ring,
        show (A.card : ℝ)*(c*((M : ℝ)/h)) = (c/(h : ℝ))*(M*(A.card : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left castBudget (by positivity)

end Erdos708
