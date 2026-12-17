import Erdos708.Collision

namespace Erdos708
open Finset

/-- Finite first moment argument for collisions. The sample space can
be any finite family of assignments, including dependent coordinates. -/
theorem exists_le_average_conflicts {Ω ι : Type*} [DecidableEq ι]
    (outcomes : Finset Ω) (ne : outcomes.Nonempty) (pairs : Finset ι)
    (conflict : Ω → ι → Prop) [DecidableRel conflict]
    (w : Ω → ℝ) (nonneg : ∀ a ∈ outcomes, 0 ≤ w a)
    (mass : ∑ a ∈ outcomes, w a = 1) :
    ∃ a ∈ outcomes, ((pairs.filter (conflict a)).card : ℝ) ≤
      ∑ i ∈ pairs, ∑ b ∈ outcomes, if conflict b i then w b else 0 := by
  classical
  let cost := fun a => ((pairs.filter (conflict a)).card : ℝ)
  obtain ⟨a,ha,minimal⟩ := outcomes.exists_min_image cost ne
  refine ⟨a,ha,?_⟩
  have lower : cost a ≤ ∑ b ∈ outcomes, w b * cost b := by
    calc
      _ = ∑ b ∈ outcomes, w b * cost a := by rw [← sum_mul, mass, one_mul]
      _ ≤ _ := sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (minimal b hb) (nonneg b hb)
  refine lower.trans_eq ?_
  simp only [cost, natCast_card_filter, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]

/-- Count coincidences over the Cartesian product of two lists.
Diagonal pairs are in bijection with the intersection. -/
theorem uniform_pair_coincidences {α : Type*} [DecidableEq α] (U V : Finset α) :
    (((U ×ˢ V).filter (fun x => x.1 = x.2)).card : ℝ) /
      ((U.card : ℝ) * V.card) = ((U ∩ V).card : ℝ) / ((U.card : ℝ) * V.card) := by
  congr 2
  symm
  apply card_bij (fun a _ => (a,a))
  · intro a ha
    obtain ⟨hu,hv⟩ := mem_inter.mp ha
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,rfl⟩
  · intro a _ b _ eq
    exact congrArg Prod.fst eq
  · rintro ⟨a,b⟩ hb
    obtain ⟨prod,eq⟩ := mem_filter.mp hb
    obtain ⟨hu,hv⟩ := mem_product.mp prod
    change a = b at eq
    subst b
    exact ⟨a,mem_inter.mpr ⟨hu,hv⟩,rfl⟩

/-- For uniform injective assignments, the marginal at a fixed slot is
uniform over the target list. Target transpositions give equal fibres. -/
theorem embedding_marginal_card {α β : Type*} [Fintype β] [Fintype (α ↪ β)]
    (a : α) (b : β) :
    (letI := Classical.decEq β; ((univ : Finset (α ↪ β)).filter (fun (f : α ↪ β) => f a = b)).card) * Fintype.card β =
      Fintype.card (α ↪ β) := by
  classical
  let fibre := fun b : β => (univ : Finset (α ↪ β)).filter (fun f => f a = b)
  have same (d : β) : (fibre d).card = (fibre b).card := by
    let sw := Equiv.swap d b
    have swapd : sw d = b := Equiv.swap_apply_left _ _
    have swapb : sw b = d := Equiv.swap_apply_right _ _
    apply card_bij (fun f _ => f.trans sw.toEmbedding)
    · intro f hf
      have eq := (mem_filter.mp hf).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      change sw (f a) = b
      rw [eq,swapd]
    · intro f _ g _ eq
      apply Function.Embedding.ext
      intro i
      exact sw.injective (congrArg (fun e : α ↪ β => e i) eq)
    · intro f hf
      refine ⟨f.trans sw.symm.toEmbedding, mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · change sw.symm (f a) = d
        rw [(mem_filter.mp hf).2]
        exact sw.symm_apply_eq.mpr swapd.symm
      · apply Function.Embedding.ext
        intro i
        exact sw.apply_symm_apply (f i)
  have sum : ∑ d : β, (fibre d).card = Fintype.card (α ↪ β) := by
    simp only [fibre, card_eq_sum_ones]
    simpa only [sum_const, Nat.nsmul_eq_mul, mul_one, card_univ] using
      (sum_fiberwise_of_maps_to (s := (univ : Finset (α ↪ β))) (g := fun f => f a)
        (fun _ _ => mem_univ _) (fun _ => (1 : ℕ)))
  simpa only [same, sum_const, card_univ, Nat.nsmul_eq_mul, Nat.mul_comm] using sum

end Erdos708
