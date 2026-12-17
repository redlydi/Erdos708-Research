import Erdos708.JointABTLabelSums
import Mathlib.Data.Fintype.Perm
open MeasureTheory Set
open scoped ENNReal
namespace Erdos708
noncomputable section

def abtBandTest {ι X : Type*} (n : ℕ) (S : Set X) (f : (Fin n → X) → ℝ≥0∞)
    (w : (Fin n → X) × (ι → ABTChart X)) : ℝ≥0∞ := by
  classical
  exact if (∀ i, w.1 i ∈ S) ∧ (∀ p : ABTSlot w.2, abtSlotPoint w.2 p ∉ S)
    then f w.1 else 0

def abtBandSlots {ι X : Type*} (S : Set X) (q : ι → ABTChart X) :=
  {p : ABTSlot q // abtSlotPoint q p ∈ S}

def abtBandGood {ι X : Type*} (n : ℕ) (S : Set X) (q : ι → ABTChart X)
    (u : ABTOrderedSlots n (ABTSlot q)) : Prop :=
  (∀ i, abtSlotPoint q (u.val i) ∈ S) ∧
  ∀ p : ABTSlot q, p ∉ Set.range u.val → abtSlotPoint q p ∉ S

def abtBandOrderEquiv {ι X : Type*} (n : ℕ) (S : Set X) (q : ι → ABTChart X) :
    {u : ABTOrderedSlots n (ABTSlot q) // abtBandGood n S q u} ≃
      (Fin n ≃ abtBandSlots S q) := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · intro u
    apply Equiv.ofBijective (fun i => ⟨u.val.val i,u.property.1 i⟩)
    exact ⟨fun i j e => u.val.property (congrArg Subtype.val e),fun ⟨p,hp⟩ => by
      have h : p ∈ Set.range u.val.val := by
        by_contra hb
        exact u.property.2 p hb hp
      obtain ⟨i,hi⟩ := h
      exact ⟨i,Subtype.ext hi⟩⟩
  · intro e
    refine ⟨⟨fun i => (e i).val, fun i j h => e.injective (Subtype.ext h)⟩,
      (fun i => (e i).property),?_⟩
    intro p hp hS
    obtain ⟨i,hi⟩ := e.surjective ⟨p,hS⟩
    exact hp ⟨i,congrArg Subtype.val hi⟩
  · intro u
    apply Subtype.ext
    apply Subtype.ext
    rfl
  · intro e
    ext i
    rfl

theorem abt_band_delete_zero {ι X : Type*} [DecidableEq ι] (n : ℕ)
    (S : Set X) (q : ι → ABTChart X) (f : (Fin n → X) → ℝ≥0∞)
    (h : ¬Nonempty (Fin n ≃ abtBandSlots S q)) :
    abtOrderedDelete n (abtBandTest n S f) q = 0 := by
  classical
  rw [abt_ordered_delete_original_sum]
  apply ENNReal.tsum_eq_zero.mpr
  intro u
  unfold abtBandTest
  split_ifs with hu
  · exact (h ⟨abtBandOrderEquiv n S q ⟨u,hu.1,
      (abt_ordered_residual_no_void n q u S).mp hu.2⟩⟩).elim
  · rfl

theorem abt_band_delete_factorial {ι X : Type*} [DecidableEq ι] (n : ℕ)
    (S : Set X) (q : ι → ABTChart X) (f : (Fin n → X) → ℝ≥0∞)
    (sym : ∀ (z : Fin n → X) (π : Equiv.Perm (Fin n)), f (z ∘ π) = f z)
    (e : Fin n ≃ abtBandSlots S q) :
    abtOrderedDelete n (abtBandTest n S f) q =
      (n.factorial : ℝ≥0∞) * f (fun i => abtSlotPoint q (e i).val) := by
  classical
  rw [abt_ordered_delete_original_sum]
  let G := {u : ABTOrderedSlots n (ABTSlot q) | abtBandGood n S q u}
  have eq (u : ABTOrderedSlots n (ABTSlot q)) :
      abtBandTest n S f (abtSlotPoint q ∘ u.val, abtOrderedResidual n q u) =
      G.indicator (fun u => f (abtSlotPoint q ∘ u.val)) u := by
    simp only [abtBandTest, abt_ordered_residual_no_void]
    split_ifs with h
    · rw [Set.indicator_of_mem (show u ∈ G from h)]
    · rw [Set.indicator_of_not_mem (show u ∉ G from h)]
  simp_rw [eq]
  rw [← tsum_subtype]
  let E : Equiv.Perm (Fin n) ≃ G := {
    toFun := fun π => (abtBandOrderEquiv n S q).symm (π.trans e)
    invFun := fun u => (abtBandOrderEquiv n S q u).trans e.symm
    left_inv := fun π => by ext i; simp
    right_inv := fun u => by
      apply (abtBandOrderEquiv n S q).injective
      ext i
      simp }
  rw [← E.tsum_eq]
  have term (π : Equiv.Perm (Fin n)) :
      f (abtSlotPoint q ∘ (E π).val.val) = f (fun i => abtSlotPoint q (e i).val) := by
    change f ((fun i => abtSlotPoint q (e i).val) ∘ π) = _
    exact sym _ π
  simp_rw [term]
  simp [tsum_fintype, Fintype.card_perm, nsmul_eq_mul]

def abtBandVoid {ι X : Type*} (S : Set X) : Set (ι → ABTChart X) :=
  {q | ∀ p : ABTSlot q, abtSlotPoint q p ∉ S}

theorem joint_abt_band_integral (n : ℕ) (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (hV : MeasurableSet (abtBandVoid (ι := ℤ) S))
    (f : (Fin n → ℝ × ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q, abtOrderedDelete n (abtBandTest n S f) q ∂jointABTPlanarLaw) =
      (∫⁻ z, f z ∂Measure.pi (fun _ : Fin n => (jointABTPlanarTail 0).restrict S)) *
        jointABTPlanarLaw (abtBandVoid S) := by
  classical
  let B : Set (Fin n → ℝ × ℝ) := Set.pi Set.univ (fun _ => S)
  have hB : MeasurableSet B := MeasurableSet.pi (Set.to_countable _) (fun _ _ => hS)
  let V := abtBandVoid (ι := ℤ) S
  let g := B.indicator f
  have hg : Measurable g := hf.indicator hB
  have hF : abtBandTest (ι := ℤ) n S f =
      fun p => V.indicator (fun _ => g p.1) p.2 := by
    funext p
    have eq (z : Fin n → ℝ × ℝ) : z ∈ B ↔ ∀ i, z i ∈ S := by simp [B]
    by_cases hz : p.1 ∈ B <;> by_cases hv : p.2 ∈ V <;>
      simp [abtBandTest,g,Set.indicator,hz,hv,show (∀ i,p.1 i ∈ S) ↔ p.1 ∈ B from (eq _).symm,
        show (∀ p' : ABTSlot p.2, abtSlotPoint p.2 p' ∉ S) ↔ p.2 ∈ V from Iff.rfl]
  have hFMeas : Measurable (abtBandTest (ι := ℤ) n S f) := by
    rw [hF]
    exact (hg.comp measurable_fst).indicator (measurable_snd hV)
  rw [joint_abt_ordered_global_mecke_product n _ hFMeas,hF]
  have ii (z : Fin n → ℝ × ℝ) : (∫⁻ q, V.indicator (fun _ => g z) q ∂jointABTPlanarLaw) = g z * jointABTPlanarLaw V := by
    rw [lintegral_indicator (show MeasurableSet V from hV),lintegral_const, Measure.restrict_apply_univ]
  simp_rw [ii]
  letI : SigmaFinite (jointABTPlanarTail 0) := by unfold jointABTPlanarTail; infer_instance
  rw [lintegral_mul_const _ hg,lintegral_indicator hB,Measure.restrict_pi_pi]

theorem joint_abt_band_symmetric_test_law (n : ℕ) (S : Set (ℝ × ℝ))
    (hS : MeasurableSet S) (hV : MeasurableSet (abtBandVoid (ι := ℤ) S))
    (f : (Fin n → ℝ × ℝ) → ℝ≥0∞) (hf : Measurable f)
    (sym : ∀ (z : Fin n → ℝ × ℝ) (π : Equiv.Perm (Fin n)), f (z ∘ π) = f z)
    (G : JointABTPlanarConfiguration → ℝ≥0∞) (hG : Measurable G)
    (yes : ∀ q (e : Fin n ≃ abtBandSlots S q), G q = f (fun i => abtSlotPoint q (e i).val))
    (no : ∀ q, ¬Nonempty (Fin n ≃ abtBandSlots S q) → G q = 0) :
    (∫⁻ q, G q ∂jointABTPlanarLaw) =
      (n.factorial : ℝ≥0∞)⁻¹ *
        ((∫⁻ z, f z ∂Measure.pi (fun _ : Fin n => (jointABTPlanarTail 0).restrict S)) *
          jointABTPlanarLaw (abtBandVoid S)) := by
  classical
  have eq (q : JointABTPlanarConfiguration) :
      abtOrderedDelete n (abtBandTest n S f) q = (n.factorial : ℝ≥0∞) * G q := by
    by_cases he : Nonempty (Fin n ≃ abtBandSlots S q)
    · obtain ⟨e⟩ := he
      rw [abt_band_delete_factorial n S q f sym e,yes q e]
    · rw [abt_band_delete_zero n S q f he,no q he,mul_zero]
  have H := joint_abt_band_integral n S hS hV f hf
  simp_rw [eq] at H
  rw [lintegral_const_mul _ hG] at H
  rw [←H,←mul_assoc,ENNReal.inv_mul_cancel,one_mul]
  · exact_mod_cast n.factorial_ne_zero
  · simp

end
end Erdos708
