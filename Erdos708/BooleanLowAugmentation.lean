import Erdos708.LowMomentCompletion

namespace Erdos708
open Finset
noncomputable section

def maskInc (D B : Finset ℕ) : ℝ := if D ⊆ B then 1 else 0

theorem boolean_signed_low_completion (J : Finset (Finset ℕ))
    (δ : Finset ℕ → ℝ) :
    ∃ c : Finset ℕ → ℝ, ∀ D ∈ J, (∑ B ∈ J, maskInc D B*c B)=δ D := by
  classical
  induction J using Finset.strongInductionOn generalizing δ with
  | _ J ih =>
    by_cases hj : J.Nonempty
    · obtain ⟨D,hd,largest⟩ := J.exists_max_image Finset.card hj
      let T := J.erase D
      have sub : T ⊂ J := erase_ssubset hd
      obtain ⟨c,hc⟩ := ih T sub (fun E => δ E-maskInc E D*δ D)
      let f := fun E => if E=D then δ D else c E
      refine ⟨f,?_⟩
      intro E he
      have je : insert D T = J := insert_erase hd
      rw [← je,sum_insert (not_mem_erase _ _)]
      have eq : (∑ B ∈ T, maskInc E B*f B) =
          ∑ B ∈ T, maskInc E B*c B := by
        apply sum_congr rfl
        intro B hb
        simp [f,(mem_erase.mp hb).1]
      rw [eq]
      by_cases ed : E=D
      · subst E
        have z : (∑ B ∈ T, maskInc D B*c B)=0 := by
          apply sum_eq_zero
          intro B hb
          have hB := mem_erase.mp hb
          have ns : ¬ D ⊆ B := fun h => hB.1 (eq_of_subset_of_card_le h (largest B hB.2)).symm
          simp [maskInc,ns]
        rw [z]
        simp [f,maskInc]
      · have et : E ∈ T := mem_erase.mpr ⟨ed,he⟩
        rw [hc E et]
        simp only [f,if_pos rfl]
        ring
    · refine ⟨0,?_⟩
      intro D hd
      exact False.elim (hj ⟨D,hd⟩)

theorem boolean_low_moment_completion (J : Finset (Finset ℕ)) (δ : Finset ℕ → ℝ) :
    ∃ lam κ : Finset ℕ → ℝ, (∀ B, 0 ≤ lam B ∧ 0 ≤ κ B) ∧
      (∀ B ∉ J, lam B=0 ∧ κ B=0) ∧
      (∀ D ∈ J, (∑ B ∈ J, maskInc D B*(lam B-κ B))=δ D) ∧
      (∀ D, (∀ B ∈ J, maskInc D B=0) →
        (∑ B ∈ J, maskInc D B*lam B)=0 ∧ (∑ B ∈ J, maskInc D B*κ B)=0) := by
  classical
  obtain ⟨c,hc⟩ := boolean_signed_low_completion J δ
  let l := fun B => if B ∈ J then max (c B) 0 else 0
  let k := fun B => if B ∈ J then max (-c B) 0 else 0
  refine ⟨l,k,?_,?_,?_,?_⟩
  · intro B
    by_cases h : B ∈ J <;> simp [l,k,h,le_max_right]
  · intro B h
    simp [l,k,h]
  · intro D hd
    rw [← hc D hd]
    apply sum_congr rfl
    intro B hb
    simp only [l,k,if_pos hb]
    have e : max (c B) 0-max (-c B) 0=c B := by
      simp only [max_def]
      split_ifs <;> linarith
    rw [e]
  · intro D h
    constructor <;> apply sum_eq_zero <;> intro B hb <;> rw [h B hb,zero_mul]

theorem boolean_high_only_comparison (R S J H : Finset (Finset ℕ))
    (L U : Finset ℕ → ℝ) (js : J ⊆ S) (sr : S ⊆ R)
    (high : ∀ i ∈ H, ∀ j ∈ J, maskInc i j = 0)
    (zero : ∀ j ∈ J, L j = 0 ∧ U j = 0) :
    let valid := fun (μ ν : Finset ℕ → ℝ) =>
      (∀ j, 0 ≤ μ j ∧ 0 ≤ ν j) ∧ (∀ j ∉ S, μ j = 0)
    let moment := fun (μ : Finset ℕ → ℝ) i => ∑ j ∈ R, maskInc i j*μ j
    let comparison := fun (μ ν : Finset ℕ → ℝ) =>
      (∑ j ∈ R, μ j*L j) ≤ ∑ j ∈ R, ν j*U j
    (∀ μ ν, valid μ ν → (∀ i ∈ J ∪ H, moment μ i = moment ν i) → comparison μ ν) ↔
    (∀ μ ν, valid μ ν → (∀ i ∈ H, moment μ i = moment ν i) → comparison μ ν) := by
  intro valid moment comparison
  constructor
  · intro all μ ν hvalid hh
    obtain ⟨lam,k,nn,supp,corr,keep⟩ :=
      boolean_low_moment_completion J (fun i => moment ν i - moment μ i)
    let μ' := fun j => μ j+lam j
    let ν' := fun j => ν j+k j
    have v : valid μ' ν' := by
      constructor
      · intro j
        exact ⟨add_nonneg (hvalid.1 j).1 (nn j).1,add_nonneg (hvalid.1 j).2 (nn j).2⟩
      · intro j hj
        have nj : j ∉ J := fun e => hj (js e)
        simp [μ',hvalid.2 j hj,(supp j nj).1]
    have sub : J ⊆ R := js.trans sr
    have sumL (i : Finset ℕ) :
        (∑ j ∈ R, maskInc i j*lam j) = ∑ j ∈ J, maskInc i j*lam j := by
      symm
      exact sum_subset sub (fun j _ hj => by rw [(supp j hj).1,mul_zero])
    have sumK (i : Finset ℕ) :
        (∑ j ∈ R, maskInc i j*k j) = ∑ j ∈ J, maskInc i j*k j := by
      symm
      exact sum_subset sub (fun j _ hj => by rw [(supp j hj).2,mul_zero])
    have lm (i : Finset ℕ) : moment μ' i = moment μ i + ∑ j ∈ J, maskInc i j*lam j := by
      dsimp [moment,μ']
      rw [← sumL i,← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    have km (i : Finset ℕ) : moment ν' i = moment ν i + ∑ j ∈ J, maskInc i j*k j := by
      dsimp [moment,ν']
      rw [← sumK i,← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    have eq (i : Finset ℕ) (hi : i ∈ J ∪ H) : moment μ' i = moment ν' i := by
      rw [lm,km]
      rcases mem_union.mp hi with hj|hh'
      · have h := corr i hj
        simp only [mul_sub,sum_sub_distrib] at h
        linarith only [h]
      · obtain ⟨a,b⟩ := keep i (high i hh')
        rw [a,b,add_zero,add_zero]
        exact hh i hh'
    have ol : (∑ j ∈ R, lam j*L j) = 0 := by
      apply sum_eq_zero
      intro j hj
      by_cases jh : j ∈ J
      · rw [(zero j jh).1,mul_zero]
      · rw [(supp j jh).1,zero_mul]
    have ou : (∑ j ∈ R, k j*U j) = 0 := by
      apply sum_eq_zero
      intro j hj
      by_cases jh : j ∈ J
      · rw [(zero j jh).2,mul_zero]
      · rw [(supp j jh).2,zero_mul]
    have h := all μ' ν' v eq
    dsimp [comparison,μ',ν'] at h ⊢
    simp only [add_mul,sum_add_distrib,ol,ou,add_zero] at h
    exact h
  · intro all μ ν valid' eq
    exact all μ ν valid' (fun i hi => eq i (mem_union_right _ hi))

end
end Erdos708
