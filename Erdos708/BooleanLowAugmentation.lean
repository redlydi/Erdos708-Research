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

/-- High-moment report §3, exact dual lower-bound form of the global
low-face augmentation identity. No attainment assumption is required. -/
theorem boolean_robust_augmentation (R J H : Finset (Finset ℕ))
    (U c μ : Finset ℕ → ℝ) (jr : J ⊆ R) (dis : Disjoint J H)
    (cp : ∀ D ∈ J, 0 ≤ c D)
    (high : ∀ D ∈ H, ∀ B ∈ J, maskInc D B = 0)
    (zero : ∀ B ∈ J, U B = 0) (v : ℝ) :
    let moment := fun (m : Finset ℕ → ℝ) D => ∑ B ∈ R, maskInc D B*m B
    let cost := fun (F : Finset (Finset ℕ)) (m n : Finset ℕ → ℝ) =>
      (∑ B ∈ R, n B*U B) + ∑ D ∈ F, c D*|moment m D-moment n D|
    (∀ lam ν : Finset ℕ → ℝ, (∀ B, 0 ≤ lam B) →
      (∀ B ∉ J, lam B=0) → (∀ B, 0 ≤ ν B) →
      v ≤ cost (J ∪ H) (fun B => μ B+lam B) ν) ↔
    (∀ ν : Finset ℕ → ℝ, (∀ B, 0 ≤ ν B) → v ≤ cost H μ ν) := by
  classical
  intro moment cost
  have restrict (m : Finset ℕ → ℝ) (supp : ∀ B ∉ J, m B=0) (D : Finset ℕ) :
      (∑ B ∈ R, maskInc D B*m B) = ∑ B ∈ J, maskInc D B*m B := by
    symm
    exact sum_subset jr (fun B _ hB => by rw [supp B hB,mul_zero])
  have extend (m a : Finset ℕ → ℝ) (supp : ∀ B ∉ J, a B=0) (D : Finset ℕ) :
      moment (fun B => m B+a B) D = moment m D + ∑ B ∈ J, maskInc D B*a B := by
    dsimp [moment]
    rw [← restrict a supp D,← sum_add_distrib]
    exact sum_congr rfl fun B _ => by ring
  have keep (a : Finset ℕ → ℝ) (D : Finset ℕ) (hd : D ∈ H) :
      (∑ B ∈ J, maskInc D B*a B)=0 :=
    sum_eq_zero fun B hb => by rw [high D hd B hb,zero_mul]
  constructor
  · intro all ν np
    obtain ⟨lam,k,nn,supp,corr,_⟩ :=
      boolean_low_moment_completion J (fun D => moment ν D-moment μ D)
    let n := fun B => ν B+k B
    have np' : ∀ B, 0 ≤ n B := fun B => add_nonneg (np B) (nn B).2
    have lm (D : Finset ℕ) := extend μ lam (fun B hb => (supp B hb).1) D
    have km (D : Finset ℕ) := extend ν k (fun B hb => (supp B hb).2) D
    have low (D : Finset ℕ) (hd : D ∈ J) :
        moment (fun B => μ B+lam B) D = moment n D := by
      change _ = moment (fun B => ν B+k B) D
      rw [lm,km]
      have h := corr D hd
      simp only [mul_sub,sum_sub_distrib] at h
      linarith only [h]
    have obj : (∑ B ∈ R, n B*U B) = ∑ B ∈ R, ν B*U B := by
      dsimp [n]
      simp only [add_mul,sum_add_distrib]
      have e : (∑ B ∈ R, k B*U B)=0 := by
        apply sum_eq_zero
        intro B _
        by_cases hb : B ∈ J
        · rw [zero B hb,mul_zero]
        · rw [(supp B hb).2,zero_mul]
      rw [e,add_zero]
    have lc : (∑ D ∈ J, c D*|moment (fun B => μ B+lam B) D-moment n D|)=0 := by
      apply sum_eq_zero
      intro D hd
      rw [low D hd,sub_self,abs_zero,mul_zero]
    have hc : (∑ D ∈ H, c D*|moment (fun B => μ B+lam B) D-moment n D|) =
        ∑ D ∈ H, c D*|moment μ D-moment ν D| := by
      apply sum_congr rfl
      intro D hd
      change c D*|moment (fun B => μ B+lam B) D-moment (fun B => ν B+k B) D| = _
      rw [lm,km,keep lam D hd,keep k D hd,add_zero,add_zero]
    have z := all lam n (fun B => (nn B).1) (fun B hb => (supp B hb).1) np'
    change v ≤ (∑ B ∈ R, n B*U B) +
      ∑ D ∈ J ∪ H, c D*|moment (fun B => μ B+lam B) D-moment n D| at z
    rw [obj,sum_union dis,lc,zero_add,hc] at z
    exact z
  · intro all lam ν _ supp np
    have hc : (∑ D ∈ H, c D*|moment (fun B => μ B+lam B) D-moment ν D|) =
        ∑ D ∈ H, c D*|moment μ D-moment ν D| := by
      apply sum_congr rfl
      intro D hd
      rw [extend μ lam supp D,keep lam D hd,add_zero]
    have lc : 0 ≤ ∑ D ∈ J, c D*|moment (fun B => μ B+lam B) D-moment ν D| :=
      sum_nonneg fun D hd => mul_nonneg (cp D hd) (abs_nonneg _)
    have z := all ν np
    change v ≤ (∑ B ∈ R, ν B*U B) +
      ∑ D ∈ H, c D*|moment μ D-moment ν D| at z
    change v ≤ (∑ B ∈ R, ν B*U B) +
      ∑ D ∈ J ∪ H, c D*|moment (fun B => μ B+lam B) D-moment ν D|
    rw [sum_union dis,hc]
    linarith only [z,lc]


end
end Erdos708
