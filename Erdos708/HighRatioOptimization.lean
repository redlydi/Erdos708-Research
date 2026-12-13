import Erdos708.FractionalRounding
import Erdos708.MomentDuality
import Erdos708.BooleanLowAugmentation

namespace Erdos708
open Finset
noncomputable section

-- A positive objective makes a feasible sublevel compact. Scaling into
-- the existing unit-box sparsification theorem preserves the row count.
private theorem positive_lp_sparse_minimum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → κ → ℝ) (b : κ → ℝ) (c : ι → ℝ) (cp : ∀ i, 0 < c i)
    (x₀ : ι → ℝ) (xp : ∀ i, 0 ≤ x₀ i)
    (xr : ∀ j, ∑ i, x₀ i*a i j=b j) :
    ∃ y : ι → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ j, ∑ i, y i*a i j=b j) ∧
      (∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → (∀ j, ∑ i, x i*a i j=b j) →
        (∑ i, c i*y i) ≤ ∑ i, c i*x i) ∧
      ((univ : Finset ι).filter (fun i => 0 < y i)).card ≤ Fintype.card κ := by
  classical
  let cost := fun x : ι → ℝ => ∑ i, c i*x i
  let B := cost x₀+1
  have bp : 0 < B := by
    have z : 0 ≤ cost x₀ := sum_nonneg fun i _ => mul_nonneg (cp i).le (xp i)
    dsimp [B]; linarith
  let A := fun i j => B*a i j/c i
  let enc := fun (x : ι → ℝ) i => c i*x i/B
  let dec := fun (z : ι → ℝ) i => B*z i/c i
  have esc (x : ι → ℝ) : (∑ i, enc x i)=cost x/B := by
    simp only [enc,cost,div_eq_mul_inv,sum_mul]
  have er (x : ι → ℝ) (j : κ) : (∑ i, enc x i*A i j)=∑ i, x i*a i j := by
    apply sum_congr rfl
    intro i _
    dsimp [enc,A]
    field_simp [bp.ne', (cp i).ne'] <;> ring
  have dr (z : ι → ℝ) (j : κ) : (∑ i, dec z i*a i j)=∑ i, z i*A i j := by
    apply sum_congr rfl
    intro i _
    dsimp [dec,A]
    ring
  have dc (z : ι → ℝ) : cost (dec z)=B*(∑ i, z i) := by
    dsimp [cost]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    dsimp [dec]
    field_simp [(cp i).ne'] <;> ring
  have enc_pos (x : ι → ℝ) (h : ∀ i, 0 ≤ x i) (i : ι) : 0 ≤ enc x i :=
    div_nonneg (mul_nonneg (cp i).le (h i)) bp.le
  have box (x : ι → ℝ) (h : ∀ i, 0 ≤ x i) (bd : cost x ≤ cost x₀) :
      enc x ∈ Set.Icc 0 1 := by
    refine ⟨enc_pos x h,fun i => ?_⟩
    have s : enc x i ≤ ∑ k, enc x k :=
      single_le_sum (fun k _ => enc_pos x h k) (mem_univ i)
    rw [esc] at s
    refine s.trans ((div_le_iff₀ bp).mpr ?_)
    dsimp [B]; linarith
  let X := Set.Icc (0 : ι → ℝ) 1 ∩ {z | (fun j => ∑ i, z i*A i j)=b}
  have cl : IsClosed {z : ι → ℝ | (fun j => ∑ i, z i*A i j)=b} :=
    isClosed_eq (continuous_pi fun j => continuous_finset_sum _ fun i _ =>
      (continuous_apply i).mul continuous_const) continuous_const
  have compact : IsCompact X := isCompact_Icc.inter_right cl
  have inside (x : ι → ℝ) (hp : ∀ i, 0 ≤ x i) (hr : ∀ j, ∑ i, x i*a i j=b j)
      (bd : cost x ≤ cost x₀) : enc x ∈ X :=
    ⟨box x hp bd,funext fun j => (er x j).trans (hr j)⟩
  have x0 := inside x₀ xp xr le_rfl
  have cont : Continuous (fun z : ι → ℝ => ∑ i, z i) :=
    continuous_finset_sum _ fun i _ => continuous_apply i
  obtain ⟨z,hz,opt⟩ := compact.exists_isMinOn ⟨enc x₀,x0⟩ cont.continuousOn
  have zr (j : κ) : ∑ i, z i*A i j=b j := congrFun hz.2 j
  obtain ⟨v,vbox,vr,vc,vf⟩ := sparse_box_solution A b z
    (fun i => ⟨hz.1.1 i,hz.1.2 i⟩) zr
  have vbd : (∑ i, v i)<1 := by
    have e : (∑ i, v i) ≤ ∑ i, enc x₀ i := vc.trans (opt x0)
    rw [esc] at e
    exact e.trans_lt ((div_lt_iff₀ bp).mpr (by dsimp [B]; linarith))
  have vlt (i : ι) : v i<1 :=
    (single_le_sum (fun k _ => (vbox k).1) (mem_univ i)).trans_lt vbd
  refine ⟨dec v,fun i => div_nonneg (mul_nonneg bp.le (vbox i).1) (cp i).le,
    fun j => (dr v j).trans (vr j),?_,?_⟩
  · intro x hp hr
    change cost (dec v) ≤ cost x
    have le0 : cost (dec v) ≤ cost x₀ := by
      rw [dc]
      have e : (∑ i, v i) ≤ ∑ i, enc x₀ i := vc.trans (opt x0)
      rw [esc] at e
      simpa [mul_comm] using (le_div_iff₀ bp).mp e
    by_cases h : cost x ≤ cost x₀
    · rw [dc]
      have e : (∑ i, v i) ≤ ∑ i, enc x i := vc.trans (opt (inside x hp hr h))
      rw [esc] at e
      have k := (le_div_iff₀ bp).mp e
      simpa [mul_comm] using k
    · exact le0.trans (le_of_not_ge h)
  · have eq : (univ.filter (fun i => 0 < dec v i)) =
        univ.filter (fun i => 0 < v i ∧ v i < 1) := by
      ext i
      simp only [mem_filter,mem_univ,true_and]
      constructor
      · intro h
        have hv : 0 < v i := by
          rcases eq_or_lt_of_le (vbox i).1 with hz|hv
          · have e : dec v i = 0 := by simp [dec,← hz]
            rw [e] at h
            exact (lt_irrefl _ h).elim
          · exact hv
        exact ⟨hv,vlt i⟩
      · intro h
        exact div_pos (mul_pos bp h.1) (cp i)
    rw [eq]
    exact vf

/-- High-moment report §4: the normalized moment LP attains its minimum
with at most one positive variable per equality, including normalization.
Targets have already been restricted to masks containing a high face. -/
theorem normalized_high_ratio_optimum (H R : Finset (Finset ℕ))
    (hr : H ⊆ R) (L U : Finset ℕ → ℝ)
    (lp : ∀ B ∈ H, 0 ≤ L B) (up : ∀ T ∈ R, 0 < U T)
    (nz : ∃ B ∈ H, 0 < L B) :
    let valid := fun (μ : H → ℝ) (ν : R → ℝ) =>
      (∀ B, 0 ≤ μ B) ∧ (∀ T, 0 ≤ ν T) ∧
      (∑ B, μ B*L B.val)=1 ∧
      (∀ D : H, (∑ B : H, μ B*maskInc D.val B.val)=
        ∑ T : R, ν T*maskInc D.val T.val)
    ∃ μ : H → ℝ, ∃ ν : R → ℝ, valid μ ν ∧
      (∀ m n, valid m n → (∑ T, ν T*U T.val) ≤ ∑ T, n T*U T.val) ∧
      ((univ : Finset H).filter (fun B => 0 < μ B)).card+
        ((univ : Finset R).filter (fun T => 0 < ν T)).card ≤ H.card+1 := by
  classical
  intro valid
  obtain ⟨B₀,hB₀,hL₀⟩ := nz
  let h₀ : H := ⟨B₀,hB₀⟩
  let r₀ : R := ⟨B₀,hr hB₀⟩
  obtain ⟨T₀,hT₀,hmin⟩ := R.exists_min_image U ⟨B₀,hr hB₀⟩
  let ε := U T₀ / ((H.card:ℝ)+1)
  have ep : 0 < ε := div_pos (up T₀ hT₀) (by positivity)
  let a : (H ⊕ R) → Option H → ℝ := fun i j => match i,j with
    | Sum.inl B, none => L B.val
    | Sum.inr _, none => 0
    | Sum.inl B, some D => maskInc D.val B.val
    | Sum.inr T, some D => -maskInc D.val T.val
  let b : Option H → ℝ := fun j => match j with | none => 1 | some _ => 0
  let c₀ : (H ⊕ R) → ℝ := Sum.elim (fun _ => 0) (fun T => U T.val)
  let c : (H ⊕ R) → ℝ := fun i => c₀ i+ε*(∑ D : H, a i (some D))
  have inc (D B : Finset ℕ) : 0 ≤ maskInc D B ∧ maskInc D B ≤ 1 := by
    unfold maskInc
    split <;> norm_num
  have cp (i : H ⊕ R) : 0 < c i := by
    cases i with
    | inl B =>
      have one : 1 ≤ ∑ D : H, maskInc D.val B.val := by
        have e := single_le_sum (fun D (_ : D ∈ (univ : Finset H)) => (inc D.val B.val).1)
          (mem_univ B)
        simpa [maskInc] using e
      change 0 < 0+ε*(∑ D : H, maskInc D.val B.val)
      exact add_pos_of_nonneg_of_pos le_rfl (mul_pos ep (lt_of_lt_of_le zero_lt_one one))
    | inr T =>
      have cap : (∑ D : H, maskInc D.val T.val) ≤ H.card := by
        simpa using sum_le_sum (s := (univ : Finset H)) (fun D _ => (inc D.val T.val).2)
      have e : ε*((H.card:ℝ)+1)=U T₀ := by
        dsimp [ε]; field_simp
      change 0 < U T.val+ε*(∑ D : H, -maskInc D.val T.val)
      rw [sum_neg_distrib]
      have v := mul_le_mul_of_nonneg_left cap ep.le
      have h := hmin T.val T.property
      nlinarith only [v,e,h,ep]
  let pack := fun (μ : H → ℝ) (ν : R → ℝ) => Sum.elim μ ν
  have rows (μ : H → ℝ) (ν : R → ℝ) :
      (∀ j, ∑ i, pack μ ν i*a i j=b j) ↔
      ((∑ B, μ B*L B.val)=1 ∧
        ∀ D : H, (∑ B : H, μ B*maskInc D.val B.val)=
          ∑ T : R, ν T*maskInc D.val T.val) := by
    constructor
    · intro h
      refine ⟨?_,fun D => ?_⟩
      · simpa [pack,a,b,Fintype.sum_sum_type] using h none
      · have e := h (some D)
        simp only [pack,a,b,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_neg,sum_neg_distrib] at e
        linarith only [e]
    · rintro ⟨norm,matchMom⟩ j
      cases j with
      | none => simpa [pack,a,b,Fintype.sum_sum_type] using norm
      | some D =>
        simp only [pack,a,b,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_neg,sum_neg_distrib]
        rw [matchMom D,add_neg_cancel]
  let μ₀ := fun B : H => if B=h₀ then 1/L B₀ else 0
  let ν₀ := fun T : R => if T=r₀ then 1/L B₀ else 0
  have nonneg₀ (i : H ⊕ R) : 0 ≤ pack μ₀ ν₀ i := by
    cases i <;> simp only [pack,Sum.elim_inl,Sum.elim_inr,μ₀,ν₀] <;>
      split <;> positivity
  have init : ∀ j, ∑ i, pack μ₀ ν₀ i*a i j=b j := by
    apply (rows μ₀ ν₀).mpr
    constructor
    · simp [μ₀,h₀,ite_mul, hL₀.ne']
    · intro D
      simp [μ₀,ν₀,h₀,r₀,ite_mul]
  have cost (x : (H ⊕ R) → ℝ) (hx : ∀ j, ∑ i, x i*a i j=b j) :
      (∑ i, c i*x i) = ∑ T : R, x (Sum.inr T)*U T.val := by
    have shift : (∑ i, (∑ D : H, a i (some D))*x i)=0 := by
      simp only [sum_mul]
      rw [sum_comm]
      apply sum_eq_zero
      intro D _
      simpa [mul_comm,b] using hx (some D)
    simp only [c,add_mul,sum_add_distrib,mul_assoc,← mul_sum,shift,mul_zero,add_zero]
    simp [c₀,Fintype.sum_sum_type,mul_comm]
  obtain ⟨y,yp,yr,opt,sparse⟩ := positive_lp_sparse_minimum a b c cp (pack μ₀ ν₀) nonneg₀ init
  let μ := fun B : H => y (Sum.inl B)
  let ν := fun T : R => y (Sum.inr T)
  have pe : pack μ ν=y := by funext i; cases i <;> rfl
  have m := (rows μ ν).mp (by rw [pe]; exact yr)
  refine ⟨μ,ν,⟨fun B => yp _,fun T => yp _,m.1,m.2⟩,?_,?_⟩
  · intro m n hm
    have r := (rows m n).mpr ⟨hm.2.2.1,hm.2.2.2⟩
    have nn (i : H ⊕ R) : 0 ≤ pack m n i := by
      cases i with
      | inl B => exact hm.1 B
      | inr T => exact hm.2.1 T
    have e := opt (pack m n) nn r
    rw [cost y yr,cost _ r] at e
    simpa [ν,pack] using e
  · have count {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
        (s.filter p).card = ∑ i ∈ s, if p i then (1 : ℕ) else 0 := by
        rw [← sum_filter]
        simp
    rw [count] at sparse
    simp only [Fintype.sum_sum_type,Fintype.card_option,Fintype.card_coe] at sparse
    change (∑ i : H, if 0 < μ i then 1 else 0) +
      (∑ i : R, if 0 < ν i then 1 else 0) ≤ H.card+1 at sparse
    rw [← count univ (fun i : H => 0 < μ i),← count univ (fun i : R => 0 < ν i)] at sparse
    exact sparse

/-- High-moment report §4: the normalized minimum characterizes the original
comparison, with its diagonal upper bound and sparse optimal measures. -/
theorem normalized_high_ratio_characterization (H R : Finset (Finset ℕ))
    (hr : H ⊆ R) (L U : Finset ℕ → ℝ)
    (lp : ∀ B ∈ H, 0 ≤ L B) (up : ∀ T ∈ R, 0 < U T)
    (nz : ∃ B ∈ H, 0 < L B) :
    let matching := fun (m : H → ℝ) (n : R → ℝ) =>
      (∀ B, 0 ≤ m B) ∧ (∀ T, 0 ≤ n T) ∧
      (∀ D : H, (∑ B : H, m B*maskInc D.val B.val)=
        ∑ T : R, n T*maskInc D.val T.val)
    let src := fun (m : H → ℝ) => ∑ B, m B*L B.val
    let tgt := fun (n : R → ℝ) => ∑ T, n T*U T.val
    ∃ μ : H → ℝ, ∃ ν : R → ℝ, matching μ ν ∧ src μ=1 ∧
      (∀ m n, matching m n → src m=1 → tgt ν ≤ tgt n) ∧
      ((∀ m n, matching m n → src m ≤ tgt n) ↔ 1 ≤ tgt ν) ∧
      (∀ B ∈ H, 0 < L B → tgt ν ≤ U B/L B) ∧
      ((univ : Finset H).filter (fun B => 0 < μ B)).card+
        ((univ : Finset R).filter (fun T => 0 < ν T)).card ≤ H.card+1 := by
  classical
  intro matching src tgt
  obtain ⟨μ,ν,hv,opt,sparse⟩ := normalized_high_ratio_optimum H R hr L U lp up nz
  have hm0 : matching μ ν := ⟨hv.1,hv.2.1,hv.2.2.2⟩
  have norm0 : src μ=1 := hv.2.2.1
  have minimum (m : H → ℝ) (n : R → ℝ) (hm : matching m n)
      (hn : src m=1) : tgt ν ≤ tgt n :=
    opt m n ⟨hm.1,hm.2.1,hn,hm.2.2⟩
  have scale {ι : Type} [Fintype ι] (m w : ι → ℝ) (c : ℝ) :
      (∑ i, (m i/c)*w i) = (∑ i, m i*w i)/c := by
    simp only [div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro i _
    ring
  refine ⟨μ,ν,hm0,norm0,minimum,?_,?_,sparse⟩
  · constructor
    · intro h
      simpa only [norm0] using h μ ν hm0
    · intro h m n hm
      have sn : 0 ≤ src m := sum_nonneg fun B _ => mul_nonneg (hm.1 B) (lp B.val B.property)
      have tn : 0 ≤ tgt n := sum_nonneg fun T _ => mul_nonneg (hm.2.1 T) (up T.val T.property).le
      rcases eq_or_lt_of_le sn with hz|hp
      · rw [← hz]
        exact tn
      · let m' : H → ℝ := fun B => m B/src m
        let n' : R → ℝ := fun T => n T/src m
        have mm : matching m' n' := by
          refine ⟨fun B => div_nonneg (hm.1 B) hp.le,
            fun T => div_nonneg (hm.2.1 T) hp.le,fun D => ?_⟩
          change (∑ B : H, (m B/src m)*maskInc D.val B.val) =
            ∑ T : R, (n T/src m)*maskInc D.val T.val
          calc
            _ = (∑ B : H, m B*maskInc D.val B.val)/src m :=
              scale m (fun B => maskInc D.val B.val) (src m)
            _ = (∑ T : R, n T*maskInc D.val T.val)/src m := by rw [hm.2.2 D]
            _ = _ := (scale n (fun T => maskInc D.val T.val) (src m)).symm
        have nn : src m'=1 := by
          change (∑ B : H, (m B/src m)*L B.val)=1
          calc
            _ = src m/src m := scale m (fun B => L B.val) (src m)
            _ = 1 := div_self hp.ne'
        have e : 1 ≤ tgt n' := h.trans (minimum m' n' mm nn)
        have eq : tgt n'=tgt n/src m := by
          dsimp [tgt,n']
          exact scale n (fun T => U T.val) (src m)
        rw [eq] at e
        simpa only [one_mul] using (le_div_iff₀ hp).mp e
  · intro B hB hL
    let h₀ : H := ⟨B,hB⟩
    let r₀ : R := ⟨B,hr hB⟩
    let m : H → ℝ := fun D => if D=h₀ then 1/L B else 0
    let n : R → ℝ := fun T => if T=r₀ then 1/L B else 0
    have hm : matching m n := by
      refine ⟨fun D => ?_,fun T => ?_,fun D => ?_⟩
      · dsimp [m]
        split <;> positivity
      · dsimp [n]
        split <;> positivity
      · simp [m,n,h₀,r₀,ite_mul]
    have hn : src m=1 := by
      simp [src,m,h₀,ite_mul,hL.ne']
    calc
      tgt ν ≤ tgt n := minimum m n hm hn
      _ = U B/L B := by simp [tgt,n,r₀,ite_mul] <;> ring

end
end Erdos708
