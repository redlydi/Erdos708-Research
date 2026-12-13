import Erdos708.ExactFarkas
import Erdos708.LowMomentCompletion
import Erdos708.BooleanLowAugmentation

namespace Erdos708
open Finset
noncomputable section

theorem exact_moment_certificate {ι ρ : Type*} (R S : Finset ρ) (J : Finset ι)
    (M : ρ → ι → ℝ) (L U : ρ → ℝ) (sub : S ⊆ R) :
    (∃ x : ι → ℝ, (∀ r ∈ R, (∑ i ∈ J, M r i*x i) ≤ U r) ∧
      ∀ r ∈ S, L r ≤ ∑ i ∈ J, M r i*x i) ↔
    ∀ μ ν : ρ → ℝ, (∀ r ∈ S, 0 ≤ μ r) → (∀ r ∈ R, 0 ≤ ν r) →
      (∀ i ∈ J, (∑ r ∈ S, μ r*M r i) = ∑ r ∈ R, ν r*M r i) →
      (∑ r ∈ S, μ r*L r) ≤ ∑ r ∈ R, ν r*U r := by
  classical
  let A := R.product ({true}:Finset Bool)
  let B := S.product ({false}:Finset Bool)
  let T := A ∪ B
  let C := fun (r : ρ × Bool) i => if r.2 then M r.1 i else -M r.1 i
  let b := fun (r : ρ × Bool) => if r.2 then U r.1 else -L r.1
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro r hr hs
    have e := (mem_product.mp hr).2
    have f := (mem_product.mp hs).2
    simp at e f
    exact Bool.noConfusion (e.symm.trans f)
  have primal :
      (∃ x : ι → ℝ, ∀ r ∈ T, (∑ i ∈ J, C r i*x i) ≤ b r) ↔
      (∃ x : ι → ℝ, (∀ r ∈ R, (∑ i ∈ J, M r i*x i) ≤ U r) ∧
        ∀ r ∈ S, L r ≤ ∑ i ∈ J, M r i*x i) := by
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨x,?_,?_⟩
      · intro r hr
        simpa [C,b] using hx (r,true) (mem_union_left _ (mem_product.mpr ⟨hr,by simp⟩))
      · intro r hr
        have h := hx (r,false) (mem_union_right _ (mem_product.mpr ⟨hr,by simp⟩))
        simpa [C,b,neg_mul,sum_neg_distrib] using h
    · rintro ⟨x,hu,hl⟩
      refine ⟨x,?_⟩
      intro r hr
      rcases mem_union.mp hr with h|h
      · obtain ⟨hr,ht⟩ := mem_product.mp h
        have e : r.2=true := mem_singleton.mp ht
        simpa [C,b,e] using hu r.1 hr
      · obtain ⟨hr,hf⟩ := mem_product.mp h
        have e : r.2=false := mem_singleton.mp hf
        simpa [C,b,e,neg_mul,sum_neg_distrib] using hl r.1 hr
  rw [← primal,indexed_unboxed_farkas]
  have split (f : ρ × Bool → ℝ) :
      (∑ r ∈ T, f r) = (∑ r ∈ R, f (r,true)) + ∑ r ∈ S, f (r,false) := by
    rw [sum_union dis]
    simp [A,B,sum_product]
  constructor
  · intro dual μ ν mp np eq
    let c := fun r : ρ × Bool => if r.2 then ν r.1 else μ r.1
    have cp (r : ρ × Bool) (hr : r ∈ T) : 0 ≤ c r := by
      rcases mem_union.mp hr with h|h
      · obtain ⟨hr,ht⟩ := mem_product.mp h
        have e : r.2=true := mem_singleton.mp ht
        simpa [c,e] using np r.1 hr
      · obtain ⟨hr,hf⟩ := mem_product.mp h
        have e : r.2=false := mem_singleton.mp hf
        simpa [c,e] using mp r.1 hr
    have zero (i : ι) (hi : i ∈ J) : (∑ r ∈ T, c r*C r i)=0 := by
      rw [split]
      simp only [c,C,if_true,if_false,mul_neg,sum_neg_distrib]
      linarith only [eq i hi]
    have v := dual c cp zero
    rw [split] at v
    simp only [c,b,if_true,if_false,mul_neg,sum_neg_distrib] at v
    linarith
  · intro comp c cp cz
    let μ := fun r => c (r,false)
    let ν := fun r => c (r,true)
    have mp (r : ρ) (hr : r ∈ S) : 0 ≤ μ r :=
      cp (r,false) (mem_union_right _ (mem_product.mpr ⟨hr,by simp⟩))
    have np (r : ρ) (hr : r ∈ R) : 0 ≤ ν r :=
      cp (r,true) (mem_union_left _ (mem_product.mpr ⟨hr,by simp⟩))
    have eq (i : ι) (hi : i ∈ J) : (∑ r ∈ S, μ r*M r i)=∑ r ∈ R, ν r*M r i := by
      have h := cz i hi
      rw [split] at h
      simp only [C,if_true,if_false,mul_neg,sum_neg_distrib] at h
      dsimp [μ,ν]
      linarith
    rw [split]
    simp only [b,if_true,if_false,mul_neg,sum_neg_distrib]
    have h := comp μ ν mp np eq
    dsimp [μ,ν] at h
    linarith only [h]

theorem high_only_certificate_equivalence (R S J H : Finset ℕ) (I : ℕ → ℕ → ℝ)
    (L U : ℕ → ℝ) (js : J ⊆ S) (sr : S ⊆ R)
    (diag : ∀ i, I i i=1) (tri : ∀ i j, j<i → I i j=0)
    (high : ∀ i ∈ H, ∀ j ∈ J, I i j=0)
    (zero : ∀ j ∈ J, L j=0 ∧ U j=0) :
    (∃ x : ℕ → ℝ, (∀ r ∈ R, (∑ i ∈ J ∪ H, I i r*x i) ≤ U r) ∧
      ∀ r ∈ S, L r ≤ ∑ i ∈ J ∪ H, I i r*x i) ↔
    (∃ x : ℕ → ℝ, (∀ r ∈ R, (∑ i ∈ H, I i r*x i) ≤ U r) ∧
      ∀ r ∈ S, L r ≤ ∑ i ∈ H, I i r*x i) := by
  classical
  rw [exact_moment_certificate R S (J ∪ H) (fun r i => I i r) L U sr,
      exact_moment_certificate R S H (fun r i => I i r) L U sr]
  have bridge (K : Finset ℕ) :
      (∀ μ ν : ℕ → ℝ, (∀ r ∈ S, 0 ≤ μ r) → (∀ r ∈ R, 0 ≤ ν r) →
        (∀ i ∈ K, (∑ r ∈ S, μ r*I i r)=∑ r ∈ R, ν r*I i r) →
        (∑ r ∈ S, μ r*L r) ≤ ∑ r ∈ R, ν r*U r) ↔
      (∀ μ ν : ℕ → ℝ, ((∀ j, 0 ≤ μ j ∧ 0 ≤ ν j) ∧ (∀ j ∉ S, μ j=0)) →
        (∀ i ∈ K, (∑ j ∈ R, I i j*μ j)=∑ j ∈ R, I i j*ν j) →
        (∑ j ∈ R, μ j*L j) ≤ ∑ j ∈ R, ν j*U j) := by
    constructor
    · intro h μ ν v eq
      have cut (f : ℕ → ℝ) : (∑ j ∈ S, μ j*f j) = ∑ j ∈ R, μ j*f j := by
        apply sum_subset sr
        intro j hj hns
        simp [v.2 j hns]
      have z := h μ ν (fun j _ => (v.1 j).1) (fun j _ => (v.1 j).2)
        (fun i hi => by rw [cut]; simpa [mul_comm] using eq i hi)
      rwa [cut] at z
    · intro h μ ν mp np eq
      let m := fun j => if j ∈ S then μ j else 0
      let n := fun j => if j ∈ R then ν j else 0
      have v : (∀ j, 0 ≤ m j ∧ 0 ≤ n j) ∧ (∀ j ∉ S, m j=0) := by
        constructor
        · intro j
          constructor
          · by_cases e : j ∈ S <;> simp [m,e,mp]
          · by_cases e : j ∈ R <;> simp [n,e,np]
        · intro j e
          simp [m,e]
      have cut (f : ℕ → ℝ) : (∑ j ∈ R, m j*f j)=∑ j ∈ S, μ j*f j := by
        rw [← sum_subset sr (fun j hj hns => by simp [m,hns]) (f := fun j => m j*f j)]
        exact sum_congr rfl fun j hj => by simp [m,hj]
      have full (f : ℕ → ℝ) : (∑ j ∈ R, n j*f j)=∑ j ∈ R, ν j*f j :=
        sum_congr rfl fun j hj => by simp [n,hj]
      have z := h m n v (fun i hi => by
        simp only [mul_comm (I i _)]
        rw [cut,full]
        exact eq i hi)
      rwa [cut,full] at z
  rw [bridge,bridge]
  exact high_only_moment_comparison R S J H I L U js sr diag tri high zero


theorem boolean_high_only_three_way (P : Finset ℕ) (K : Finset (Finset ℕ))
    (w : ℕ → ℝ) (d : ℝ) (dp : 0 ≤ d)
    (wp : ∀ i ∈ P, 0 ≤ w i) (sub : K ⊆ P.powerset) :
    let H := K.filter (fun D => D.Nonempty ∧ d < D.sum w)
    let U := fun B : Finset ℕ => max (B.sum w-d) 0
    let L := fun B : Finset ℕ => max (B.sum w-1-d) 0
    let cert := fun F : Finset (Finset ℕ) => ∃ a : Finset ℕ → ℝ,
      (∀ B ∈ P.powerset, (∑ D ∈ F, maskInc D B*a D) ≤ U B) ∧
      (∀ B ∈ K, L B ≤ ∑ D ∈ F, maskInc D B*a D)
    let cmp := fun F : Finset (Finset ℕ) =>
      ∀ μ ν : Finset ℕ → ℝ, (∀ B ∈ K, 0 ≤ μ B) →
        (∀ B ∈ P.powerset, 0 ≤ ν B) →
        (∀ D ∈ F, (∑ B ∈ K, μ B*maskInc D B)=
          ∑ B ∈ P.powerset, ν B*maskInc D B) →
        (∑ B ∈ K, μ B*L B) ≤ ∑ B ∈ P.powerset, ν B*U B
    (cmp (K.filter Finset.Nonempty) ↔ cmp H) ∧
      (cmp H ↔ cert H) ∧ (cmp (K.filter Finset.Nonempty) ↔ cert (K.filter Finset.Nonempty)) := by
  classical
  intro H U L cert cmp
  let J := K.filter (fun D => D.Nonempty ∧ D.sum w ≤ d)
  have jsub : J ⊆ K := filter_subset _ _
  have split : J ∪ H = K.filter Finset.Nonempty := by
    ext D
    simp only [J,H,mem_union,mem_filter]
    constructor
    · rintro (⟨h,hn,_⟩|⟨h,hn,_⟩) <;> exact ⟨h,hn⟩
    · rintro ⟨h,hn⟩
      rcases le_or_gt (D.sum w) d with e|e
      · exact Or.inl ⟨h,hn,e⟩
      · exact Or.inr ⟨h,hn,e⟩
  have high (D : Finset ℕ) (hd : D ∈ H) (B : Finset ℕ) (hb : B ∈ J) :
      maskInc D B=0 := by
    have ns : ¬D ⊆ B := by
      intro incl
      have bP := mem_powerset.mp (sub (mem_filter.mp hb).1)
      have h := sum_le_sum_of_subset_of_nonneg incl (fun i hi _ => wp i (bP hi))
      exact (not_lt_of_ge (h.trans (mem_filter.mp hb).2.2)) (mem_filter.mp hd).2.2
    simp [maskInc,ns]
  have low (B : Finset ℕ) (hb : B ∈ J) : L B=0 ∧ U B=0 := by
    have h := (mem_filter.mp hb).2.2
    exact ⟨max_eq_right (by dsimp [L]; linarith),max_eq_right (by dsimp [U]; linarith)⟩
  have bridge (F : Finset (Finset ℕ)) :
      cmp F ↔
      (∀ μ ν : Finset ℕ → ℝ,
        ((∀ B, 0 ≤ μ B ∧ 0 ≤ ν B) ∧ (∀ B ∉ K, μ B=0)) →
        (∀ D ∈ F, (∑ B ∈ P.powerset, maskInc D B*μ B)=
          ∑ B ∈ P.powerset, maskInc D B*ν B) →
        (∑ B ∈ P.powerset, μ B*L B) ≤ ∑ B ∈ P.powerset, ν B*U B) := by
    dsimp [cmp]
    constructor
    · intro h μ ν v eq
      have cut (f : Finset ℕ → ℝ) : (∑ B ∈ K, μ B*f B)=∑ B ∈ P.powerset, μ B*f B := by
        apply sum_subset sub
        intro B _ hB
        rw [v.2 B hB,zero_mul]
      have z := h μ ν (fun B _ => (v.1 B).1) (fun B _ => (v.1 B).2)
        (fun D hD => by rw [cut]; simpa [mul_comm] using eq D hD)
      rwa [cut] at z
    · intro h μ ν mp np eq
      let m := fun B => if B ∈ K then μ B else 0
      let n := fun B => if B ∈ P.powerset then ν B else 0
      have v : (∀ B, 0 ≤ m B ∧ 0 ≤ n B) ∧ (∀ B ∉ K, m B=0) := by
        constructor
        · intro B
          constructor
          · by_cases e : B ∈ K <;> simp [m,e,mp]
          · by_cases e : B ∈ P.powerset <;> simp [n,e,np]
        · intro B e
          simp only [m,if_neg e]
      have cut (f : Finset ℕ → ℝ) : (∑ B ∈ P.powerset, m B*f B)=∑ B ∈ K, μ B*f B := by
        rw [← sum_subset sub (fun B _ hB => by simp only [m,if_neg hB,zero_mul]) (f := fun B => m B*f B)]
        exact sum_congr rfl fun B hB => by simp only [m,if_pos hB]
      have full (f : Finset ℕ → ℝ) : (∑ B ∈ P.powerset, n B*f B)=∑ B ∈ P.powerset, ν B*f B :=
        sum_congr rfl fun B hB => by simp only [n,if_pos hB]
      have z := h m n v (fun D hD => by
        simp only [mul_comm (maskInc D _)]
        rw [cut,full]
        exact eq D hD)
      rwa [cut,full] at z
  have equiv (F : Finset (Finset ℕ)) : cert F ↔ cmp F := by
    exact exact_moment_certificate P.powerset K F (fun B D => maskInc D B) L U sub
  refine ⟨?_,(equiv H).symm,(equiv _).symm⟩
  rw [← split,bridge,bridge]
  exact boolean_high_only_comparison P.powerset K J H L U jsub sub high low

end
end Erdos708
