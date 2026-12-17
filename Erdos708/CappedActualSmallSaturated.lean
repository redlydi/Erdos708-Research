import Erdos708.CappedActualAssembly

namespace Erdos708
open Finset
noncomputable section

/-- §9 small saturated class: once the quotient cut is at least the
square root, at most one regular singleton is omitted. -/
theorem capped_small_saturated_regular_cut (R : Finset ℕ) (Q W : ℝ)
    (z : ℕ→ℝ) (Qn : 0≤Q) (Q2 : W≤Q^2)
    (pos : ∀ p∈R, 0<p) (size : ((R.prod id:ℕ):ℝ)≤W)
    (unit : ∀ p∈R, z p≤1) :
    (R.filter (fun p : ℕ => Q<(p:ℝ))).sum z≤1 := by
  classical
  let G := R.filter (fun p : ℕ => Q<(p:ℝ))
  have card : G.card≤1 := by
    apply card_le_one.mpr
    intro p hp q hq
    by_contra dif
    have pr := (mem_filter.mp hp).1
    have qr := (mem_filter.mp hq).1
    have pair : ({p,q}:Finset ℕ)⊆R :=
      insert_subset pr (singleton_subset_iff.mpr qr)
    have hprod : ({p,q}:Finset ℕ).prod id≤R.prod id := prod_le_prod_of_subset_of_one_le' pair (fun a ha _ => pos a ha)
    have ab : (p:ℝ)*(q:ℝ)≤((R.prod id:ℕ):ℝ) := by
      exact_mod_cast (show p*q≤R.prod id by
        simpa [prod_insert, dif] using hprod)
    have qbig := (mem_filter.mp hq).2
    have pbig := (mem_filter.mp hp).2
    have x := mul_lt_mul_of_pos_right pbig (lt_of_le_of_lt Qn qbig)
    have y := mul_le_mul_of_nonneg_left qbig.le Qn
    nlinarith only [x,y,ab,size,Q2]
  calc
    _ ≤ ∑ _p∈G, (1:ℝ) := sum_le_sum (fun p hp => unit p ((mem_filter.mp hp).1))
    _ = (G.card:ℝ) := by simp
    _ ≤ 1 := by exact_mod_cast card

/-- Finite §9 payment for a fixed expanded saturated profile: base
and singleton capacities can overlap on the target because the
actual saturated hinge covers their additive charges. -/
theorem capped_small_saturated_profile_credit (A I Q : Finset ℕ)
    (srcBank tgtBank : ℕ→Finset ℕ)
    (c α : ℝ) (z Y Y₀ : ℕ→ℝ)
    (sat : 1≤c) (αn : 0≤α)
    (price : ∀ q∈Q, 0≤z q)
    (subA : ∀ q∈Q, srcBank q⊆A) (subI : ∀ q∈Q, tgtBank q⊆I)
    (source : ∀ b∈A, Y b ≤ c+1+∑ q∈Q, (if b∈srcBank q then z q else 0))
    (target : ∀ b∈I, c+∑ q∈Q, (if b∈tgtBank q then z q else 0)≤Y₀ b)
    (base : α*(A.card:ℝ)≤I.card)
    (reg : ∀ q∈Q, α*((srcBank q).card:ℝ)≤(tgtBank q).card) :
    α*(∑ b∈A,max (Y b-2) 0)≤∑ b∈I,max (Y₀ b-1) 0 := by
  classical
  let L (F : ℕ→Finset ℕ) (b : ℕ) := ∑ q∈Q, (if b∈F q then z q else 0)
  have pay0 (F : ℕ→Finset ℕ) (b : ℕ) : 0≤L F b := by
    apply sum_nonneg
    intro q hq
    by_cases h : b∈F q <;> simp [h,price q hq]
  have equality (F : ℕ→Finset ℕ) (S : Finset ℕ) (sub : ∀ q∈Q, F q⊆S) :
      ∑ b∈S,(c-1+L F b)=(c-1)*(S.card:ℝ)+∑ q∈Q, z q*((F q).card:ℝ) := by
    rw [sum_add_distrib]
    congr 1
    · simp [mul_comm]; ring
    · unfold L
      rw [sum_comm]
      apply sum_congr rfl
      intro q hq
      calc
        _ = ∑ b∈S, z q*(if b∈F q then 1 else 0) := by
          apply sum_congr rfl
          intro b hb
          by_cases h:b∈F q <;> simp [h]
        _ = _ := by
          rw [← mul_sum,sum_boole]
          rw [show S.filter (fun b => b∈F q)=F q by
            ext b
            exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨sub q hq h,h⟩⟩]
  have sup : (∑ b∈A,max (Y b-2) 0) ≤ ∑ b∈A,(c-1+L srcBank b) := by
    apply sum_le_sum
    intro b hb
    exact max_le (by have z := source b hb; change Y b≤c+1+L srcBank b at z; linarith only [z])
      (add_nonneg (sub_nonneg.mpr sat) (pay0 srcBank b))
  have inf : (∑ b∈I,(c-1+L tgtBank b))≤∑ b∈I,max (Y₀ b-1) 0 := by
    apply sum_le_sum
    intro b hb
    have zh := target b hb
    change c+L tgtBank b≤Y₀ b at zh
    exact (by linarith only [zh] : c-1+L tgtBank b≤Y₀ b-1).trans (le_max_left _ _)
  have weight := sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (reg q hq) (price q hq)
  calc
    _ ≤ α*(∑ b∈A,(c-1+L srcBank b)) := mul_le_mul_of_nonneg_left sup αn
    _ = (c-1)*(α*(A.card:ℝ))+∑ q∈Q,z q*(α*((srcBank q).card:ℝ)) := by
      rw [equality srcBank A subA,mul_add,mul_sum]
      congr 1 <;> ring
    _ ≤ (c-1)*(I.card:ℝ)+∑ q∈Q,z q*((tgtBank q).card:ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left base (sub_nonneg.mpr sat)) weight
    _ = ∑ b∈I,(c-1+L tgtBank b) := (equality tgtBank I subI).symm
    _ ≤ _ := inf

end
end Erdos708
