import Erdos708.FourPrimeLLL
import Mathlib.Combinatorics.Hall.Finite

namespace Erdos708
open Finset

set_option maxHeartbeats 3000000 in
/-- Hall on copies within each core, then the incidence form of the local lemma.
The degree bound counts the core itself. -/
theorem core_hall_placement {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (W : ι → Finset ℕ) (K : ℕ) (kp : 0 < K)
    (dp : ∀ i, 0 < d i)
    (degree : ∀ i, 8 * (((univ.image d).filter (fun e => 1 < (d i).gcd e)).card) ≤ K)
    (expand : ∀ T : Finset ι, ∀ c : ℕ, (∀ i ∈ T, d i = c) →
      K * T.card ≤ (T.biUnion W).card) :
    ∃ a : ι → ℕ, (∀ i, a i ∈ W i) ∧
      ∀ i j, i ≠ j → a i = a j → (d i).Coprime (d j) := by
  classical
  let I := fun c => {i : ι // d i = c}
  have hall (c : ℕ) : ∃ f : I c × Fin K → ℕ, Function.Injective f ∧
      ∀ z, f z ∈ W z.1.val := by
    apply (all_card_le_biUnion_card_iff_existsInjective' (fun z : I c × Fin K => W z.1.val)).mp
    intro S
    let T := S.image (fun z => z.1.val)
    have inside (i : ι) (hi : i ∈ T) : d i = c := by
      obtain ⟨z,_,rfl⟩ := mem_image.mp hi
      exact z.1.property
    calc
      S.card ≤ ((univ : Finset (Fin K)) ×ˢ T).card := by
        apply card_le_card_of_injOn (fun z => (z.2,z.1.val))
        · intro z hz
          exact mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hz⟩
        · intro x _ y _ eq
          exact Prod.ext (Subtype.ext (congrArg Prod.snd eq)) (congrArg Prod.fst eq)
      _ = K * T.card := by simp
      _ ≤ _ := (expand T c inside).trans (by
        apply card_le_card
        intro b hb
        obtain ⟨i,hi,hb⟩ := mem_biUnion.mp hb
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
        exact mem_biUnion.mpr ⟨z,hz,hb⟩)
  choose f inj hf using hall
  let g := fun (i : ι) (k : Fin K) => f (d i) (⟨i,rfl⟩,k)
  let V := fun i => univ.image (g i)
  have size (i : ι) : (V i).card = K := by
    have h : Function.Injective (g i) := fun _ _ e => congrArg Prod.snd (inj (d i) e)
    simp [V,card_image_of_injective _ h]
  have unique (c : ℕ) (i j : ι) (hi : d i = c) (hj : d j = c)
      (k l : Fin K) (eq : g i k = g j l) : i = j := by
    have aux (a : ι) (ha : d a = c) (m : Fin K) :
        g a m = f c (⟨a,ha⟩,m) := by subst ha; rfl
    rw [aux i hi,aux j hj] at eq
    exact congrArg (fun z : I c × Fin K => z.1.val) (inj c eq)
  have budget (i : ι) :
      ∑ j ∈ (univ : Finset ι).filter (fun j => j ≠ i ∧ 1 < (d i).gcd (d j)),
        listCollisionRisk V i j ≤ 1/8 := by
    let R := (univ : Finset ι).filter (fun j => j ≠ i ∧ 1 < (d i).gcd (d j))
    let H := (univ.image d).filter (fun e => 1 < (d i).gcd e)
    have count (b : ℕ) : (R.filter (fun j => b ∈ V j)).card ≤ H.card := by
      apply card_le_card_of_injOn d
      · intro j hj
        exact mem_filter.mpr ⟨mem_image_of_mem d (mem_univ j),
          (mem_filter.mp (mem_filter.mp hj).1).2.2⟩
      · intro j hj l hl e
        obtain ⟨k,_,hk⟩ := mem_image.mp (mem_filter.mp hj).2
        obtain ⟨m,_,hm⟩ := mem_image.mp (mem_filter.mp hl).2
        exact unique (d l) j l e rfl k m (hk.trans hm.symm)
    have total : (∑ j ∈ R, (V i ∩ V j).card) ≤ K * H.card := by
      calc
        _ = ∑ j ∈ R, ∑ b ∈ V i, if b ∈ V j then 1 else 0 := by
          apply sum_congr rfl
          intro j _
          rw [← sum_filter]
          simp [filter_mem_eq_inter]
        _ = ∑ b ∈ V i, (R.filter (fun j => b ∈ V j)).card := by
          rw [sum_comm]
          simp only [sum_boole,Nat.cast_id]
        _ ≤ ∑ _b ∈ V i, H.card := sum_le_sum (fun b _ => count b)
        _ = _ := by simp [size]
    have bound : 8 * (∑ j ∈ R, (V i ∩ V j).card) ≤ K*K := by
      refine (Nat.mul_le_mul_left 8 total).trans ?_
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left K (degree i)
    simp only [listCollisionRisk,size,← sum_div,← Nat.cast_sum]
    apply (div_le_iff₀ (by positivity)).mpr
    have hr : (8:ℝ) * ↑(∑ j ∈ R, (V i ∩ V j).card) ≤ (K:ℝ)*K := by exact_mod_cast bound
    dsimp [R] at hr
    linarith only [hr]
  obtain ⟨a,ha,free⟩ := actual_list_conflict_placement d V dp
    (fun i => card_pos.mp (by rw [size]; exact kp)) budget
  refine ⟨a,fun i => ?_,free⟩
  obtain ⟨k,_,hk⟩ := mem_image.mp (ha i)
  rw [← hk]
  exact hf (d i) (⟨i,rfl⟩,k)

end Erdos708
