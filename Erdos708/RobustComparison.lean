import Erdos708.MomentDuality
import Erdos708.CertificateBounds

namespace Erdos708
open Finset
variable {R D J : Type*} [Fintype R] [Fintype D] [Fintype J]

/-- Moment projection (13). R indexes masks and D the nonempty feasible
faces. The source bound is needed only on the support of the source. -/
theorem robust_certificate_transfer (M : R → D → ℝ) (a c : D → ℝ)
    (μ ν L U loss : R → ℝ) (mp : 0 ≤ μ) (np : 0 ≤ ν)
    (box : ∀ d, |a d| ≤ c d)
    (src : ∀ r, 0 < μ r → L r - loss r ≤ maskEval M a r)
    (dst : ∀ r, maskEval M a r ≤ U r) :
    (∑ r, μ r * L r) - ∑ r, μ r * loss r ≤
      (∑ r, ν r * U r) + momentPenalty M c μ ν := by
  have lower : (∑ r, μ r * L r) - ∑ r, μ r * loss r ≤ ∑ r, μ r * maskEval M a r := by
    rw [← sum_sub_distrib]
    refine sum_le_sum fun r _ => ?_
    rw [← mul_sub]
    rcases (mp r).eq_or_lt with e|h
    · simp [← show 0 = μ r from e]
    exact mul_le_mul_of_nonneg_left (src r h) h.le
  have upper : (∑ r, ν r * maskEval M a r) ≤ ∑ r, ν r * U r :=
    sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (dst r) (np r)
  refine lower.trans (le_trans ?_ (add_le_add_right upper _))
  rw [mask_moment_pairing,mask_moment_pairing,← sub_le_iff_le_add',← sum_sub_distrib]
  refine sum_le_sum fun d _ => ?_
  rw [← mul_sub,abs_sub_comm]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (box d) (abs_nonneg _))

/-- Theorem 3 (17) conditional on the certificate of (15)–(16).
I is the singleton incidence matrix. M is the feasible incidence matrix. -/
theorem variance_robust_of_certificate (M : R → D → ℝ) (I : R → J → ℝ)
    (a : D → ℝ) (w : J → ℝ) (μ ν L U : R → ℝ) (mp : 0 ≤ μ) (np : 0 ≤ ν)
    (box : ∀ d, |a d| ≤ 1)
    (src : ∀ r, 0 < μ r → L r - 1/2 * (∑ j, w j*(1-w j)*I r j) ≤ maskEval M a r)
    (dst : ∀ r, maskEval M a r ≤ U r) :
    (∑ r, μ r * L r) ≤ (∑ r, ν r * U r) +
      (∑ d, |maskMoment M μ d - maskMoment M ν d|) +
      1/2 * ∑ j, w j*(1-w j)*maskMoment I μ j := by
  have b := robust_certificate_transfer M a (fun _ => 1) μ ν L U
    (fun r => 1/2 * (∑ j, w j*(1-w j)*I r j)) mp np box src dst
  have e := mask_moment_pairing I (fun j => w j*(1-w j)) μ
  unfold maskEval at e
  simp only [momentPenalty,one_mul,mul_left_comm (μ _) (1/2:ℝ),← mul_sum,e,
    abs_sub_comm (maskMoment M ν _) (maskMoment M μ _)] at b
  linarith only [b]

noncomputable section

def marginalInc (d v z : ℝ) : ℝ := max (v+z-d) 0 - max (v-d) 0

private theorem marginal_inc_nonneg (d v z : ℝ) (hz : 0 ≤ z) :
    0 ≤ marginalInc d v z := by
  unfold marginalInc
  simp only [max_def]
  split_ifs <;> linarith

private theorem marginal_inc_mono (d v u z : ℝ) (h : v ≤ u) (hz : 0 ≤ z) :
    marginalInc d v z ≤ marginalInc d u z := by
  unfold marginalInc
  simp only [max_def]
  split_ifs <;> linarith

private theorem marginal_ordered_hinge (B : Finset ℕ) (w : ℕ → ℝ) (d : ℝ)
    (dp : 0 ≤ d) :
    (∑ q ∈ B, marginalInc d ((B.filter (· < q)).sum w) (w q)) =
      max (B.sum w-d) 0 := by
  induction B using Finset.induction_on_max with
  | h0 => simp [max_eq_right (show -d ≤ 0 by linarith)]
  | @step q B h ih =>
    have nq : q ∉ B := fun g => lt_irrefl q (h _ g)
    have eq (i : ℕ) (g : i ∈ B) :
        (insert q B).filter (· < i) = B.filter (· < i) := by
      rw [filter_insert,if_neg (not_lt.mpr (h i g).le)]
    rw [sum_insert nq,sum_insert nq,filter_insert,if_neg (lt_irrefl _),filter_true_of_mem h]
    have e := sum_congr (s₁ := B) (s₂ := B) rfl
      (f := fun i => marginalInc d (((insert q B).filter (· < i)).sum w) (w i))
      (g := fun i => marginalInc d ((B.filter (· < i)).sum w) (w i))
      (fun i hi => by dsimp only; rw [eq i hi])
    rw [e,ih]
    unfold marginalInc
    rw [add_comm (w q) (B.sum w)]
    ring

/-- Moment projection §3 (10)–(13). Each good root supplies the actual
loc link certificate. Compatibility is precisely the original condition
that every predecessor in a feasible row is in the root's link universe.
The global polynomial, its support and its coefficient box are constructed,
not assumed. No claim that every root admits a certificate is made. -/
theorem marginal_lift_robust (P : Finset ℕ) (K : Finset (Finset ℕ))
    (good : Finset ℕ) (C : ℕ → Finset ℕ) (w : ℕ → ℝ) (d : ℝ)
    (dp : 0 ≤ d) (wp : ∀ i ∈ P, 0 ≤ w i ∧ w i ≤ 1)
    (kg : K ⊆ P.powerset) (down : ∀ B ∈ K, ∀ D ⊆ B, D ∈ K)
    (pred : ∀ q ∈ good, ∀ i ∈ C q, i < q)
    (link : ∀ B ∈ K, ∀ q ∈ B, q ∈ good → B.filter (· < q) ⊆ C q)
    (a : ℕ → Finset ℕ → ℝ)
    (support : ∀ q ∈ good, ∀ D, ¬(D ⊆ C q ∧ insert q D ∈ K) → a q D=0)
    (upper : ∀ q ∈ good, ∀ T ⊆ C q,
      booleanValue (a q) T ≤ marginalInc d (T.sum w) (w q))
    (lower : ∀ q ∈ good, ∀ T ⊆ C q, insert q T ∈ K →
      marginalInc (d+1) (T.sum w) (w q) ≤ booleanValue (a q) T)
    (μ ν : Finset ℕ → ℝ) (mp : ∀ B ∈ K, 0 ≤ μ B)
    (np : ∀ B ∈ P.powerset, 0 ≤ ν B) :
    let F := K.filter Finset.Nonempty
    let loss := fun B : Finset ℕ => ∑ q ∈ B \ good,
      marginalInc (d+1) ((B.filter (· < q)).sum w) (w q)
    let moment := fun (R : Finset (Finset ℕ)) (m : Finset ℕ → ℝ) D =>
      ∑ B ∈ R, m B*(if D ⊆ B then 1 else 0)
    (∑ B ∈ K, μ B*max (B.sum w-d-1) 0) - ∑ B ∈ K, μ B*loss B ≤
      (∑ B ∈ P.powerset, ν B*max (B.sum w-d) 0) +
      ∑ D ∈ F, (3:ℝ)^D.card*|moment K μ D-moment P.powerset ν D| := by
  classical
  intro F loss moment
  let b := fun D : Finset ℕ => ∑ q ∈ good, if q ∈ D then a q (D.erase q) else 0
  have bs (D : Finset ℕ) (hd : D ∉ F) : b D=0 := by
    apply sum_eq_zero
    intro q hq
    by_cases h : q ∈ D
    · rw [if_pos h]
      apply support q hq
      intro e
      exact hd (mem_filter.mpr ⟨by simpa only [insert_erase h] using e.2,⟨q,h⟩⟩)
    · exact if_neg h
  have rootEval (B : Finset ℕ) (q : ℕ) (hq : q ∈ good) :
      (∑ D ∈ B.powerset, if q ∈ D then a q (D.erase q) else 0) =
        if q ∈ B then booleanValue (a q) (B ∩ C q) else 0 := by
    by_cases h : q ∈ B
    · rw [if_pos h]
      have part (D : Finset ℕ) (hd : D ∈ (B.erase q).powerset) : q ∉ D :=
        fun e => (not_mem_erase q B) (mem_powerset.mp hd e)
      have s0 : (∑ D ∈ (B.erase q).powerset, if q ∈ D then a q (D.erase q) else 0)=0 :=
        sum_eq_zero fun D hd => if_neg (part D hd)
      have s1 : (∑ D ∈ (B.erase q).powerset,
          if q ∈ insert q D then a q ((insert q D).erase q) else 0) =
          ∑ D ∈ (B.erase q).powerset, a q D := by
        apply sum_congr rfl
        intro D hd
        simp [part D hd]
      have sub : B ∩ C q ⊆ B.erase q := by
        intro i hi
        obtain ⟨hb,hc⟩ := mem_inter.mp hi
        exact mem_erase.mpr ⟨ne_of_lt (pred q hq i hc),hb⟩
      calc
        _ = (∑ D ∈ (B.erase q).powerset, if q ∈ D then a q (D.erase q) else 0) +
            ∑ D ∈ (B.erase q).powerset, if q ∈ insert q D then a q ((insert q D).erase q) else 0 := by
          rw [← sum_powerset_insert (not_mem_erase q B),insert_erase h]
        _ = ∑ D ∈ (B.erase q).powerset, a q D := by rw [s0,s1,zero_add]
        _ = _ := by
          unfold booleanValue
          symm
          apply sum_subset (fun D hd => mem_powerset.mpr ((mem_powerset.mp hd).trans sub))
          intro D hd hn
          apply support q hq
          intro e
          exact hn (mem_powerset.mpr (subset_inter ((mem_powerset.mp hd).trans (erase_subset _ _)) e.1))
    · rw [if_neg h]
      exact sum_eq_zero fun D hd => if_neg (fun e => h (mem_powerset.mp hd e))
  have eval (B : Finset ℕ) :
      booleanValue b B = ∑ q ∈ B ∩ good, booleanValue (a q) (B ∩ C q) := by
    unfold booleanValue
    change (∑ D ∈ B.powerset, ∑ q ∈ good, if q ∈ D then a q (D.erase q) else 0) = _
    rw [sum_comm]
    calc
      _ = ∑ q ∈ good, if q ∈ B then booleanValue (a q) (B ∩ C q) else 0 :=
        sum_congr rfl fun q hq => rootEval B q hq
      _ = _ := by
        rw [← sum_filter]
        congr 1
        ext q
        simp [and_comm]
  have upB (B : Finset ℕ) (hb : B ∈ P.powerset) :
      booleanValue b B ≤ max (B.sum w-d) 0 := by
    rw [eval,← marginal_ordered_hinge B w d dp]
    have bd : (∑ q ∈ B ∩ good, booleanValue (a q) (B ∩ C q)) ≤
        ∑ q ∈ B ∩ good, marginalInc d ((B.filter (· < q)).sum w) (w q) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨qb,qg⟩ := mem_inter.mp hq
      have sub : B ∩ C q ⊆ B.filter (· < q) := by
        intro i hi
        exact mem_filter.mpr ⟨(mem_inter.mp hi).1,pred q qg i (mem_inter.mp hi).2⟩
      exact (upper q qg _ inter_subset_right).trans (marginal_inc_mono d _ _ _
        (sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => (wp i (mem_powerset.mp hb (mem_filter.mp hi).1)).1))
        (wp q (mem_powerset.mp hb qb)).1)
    exact bd.trans (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun q hq _ =>
      marginal_inc_nonneg _ _ _ (wp q (mem_powerset.mp hb hq)).1))
  have loB (B : Finset ℕ) (hb : B ∈ K) :
      0 ≤ booleanValue b B ∧ max (B.sum w-d-1) 0-loss B ≤ booleanValue b B := by
    rw [eval]
    have subB := mem_powerset.mp (kg hb)
    have loc (q : ℕ) (hq : q ∈ B ∩ good) :
        marginalInc (d+1) ((B.filter (· < q)).sum w) (w q) ≤ booleanValue (a q) (B ∩ C q) := by
      obtain ⟨qb,qg⟩ := mem_inter.mp hq
      have eq : B.filter (· < q) = B ∩ C q := by
        ext i
        constructor
        · intro hi
          exact mem_inter.mpr ⟨(mem_filter.mp hi).1,link B hb q qb qg hi⟩
        · intro hi
          exact mem_filter.mpr ⟨(mem_inter.mp hi).1,pred q qg i (mem_inter.mp hi).2⟩
      rw [eq]
      exact lower q qg _ inter_subset_right (down B hb _ (by
        intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · exact qb
        · exact (mem_inter.mp hi).1))
    constructor
    · exact sum_nonneg fun q hq => (marginal_inc_nonneg _ _ _
        (wp q (subB (mem_inter.mp hq).1)).1).trans (loc q hq)
    · have bd := sum_le_sum loc
      have eq : B \ (B ∩ good) = B \ good := by
        ext q
        simp only [mem_sdiff,mem_inter]
        exact ⟨fun h => ⟨h.1,fun hg => h.2 ⟨h.1,hg⟩⟩,
          fun h => ⟨h.1,fun hg => h.2 hg.2⟩⟩
      have all : (∑ q ∈ B \ (B ∩ good), marginalInc (d+1) ((B.filter (· < q)).sum w) (w q)) +
          (∑ q ∈ B ∩ good, marginalInc (d+1) ((B.filter (· < q)).sum w) (w q)) =
          ∑ q ∈ B, marginalInc (d+1) ((B.filter (· < q)).sum w) (w q) :=
        sum_sdiff inter_subset_left
      rw [eq,marginal_ordered_hinge B w (d+1) (by linarith)] at all
      have e : B.sum w-(d+1)=B.sum w-d-1 := by ring
      rw [e] at all
      change max (B.sum w-d-1) 0 -
        (∑ q ∈ B \ good, marginalInc (d+1) ((B.filter (· < q)).sum w) (w q)) ≤ _
      linarith only [all,bd]
  have box (D : Finset ℕ) (hd : D ∈ F) : |b D| ≤ (3:ℝ)^D.card := by
    rw [← certificate_inversion b D]
    have h := cheap_mask_bound (booleanValue b) D 1 (by norm_num) (by
      intro A ha
      have ak := down D (mem_filter.mp hd).1 A ha
      have ub := upB A (kg ak)
      have nn := (loB A ak).1
      have aw : A.sum w ≤ A.card := by
        simpa using sum_le_sum (s := A) (fun i hi => (wp i (mem_powerset.mp (kg ak) hi)).2)
      rw [abs_of_nonneg nn,mul_one]
      exact ub.trans (max_le (by linarith) (by positivity)))
    simpa using h
  have ev (B : Finset ℕ) :
      booleanValue b B = ∑ D ∈ F, b D*(if D ⊆ B then 1 else 0) := by
    unfold booleanValue
    have cut : (∑ D ∈ B.powerset ∩ F, b D) = ∑ D ∈ B.powerset, b D :=
      sum_subset inter_subset_left fun D hd hn => bs D (fun hf => hn (mem_inter.mpr ⟨hd,hf⟩))
    have eq : B.powerset ∩ F = F.filter (· ⊆ B) := by ext D; simp [and_comm]
    rw [← cut,eq,sum_filter]
    exact sum_congr rfl fun D _ => by by_cases h : D ⊆ B <;> simp [h]
  have pair (R : Finset (Finset ℕ)) (m : Finset ℕ → ℝ) :
      (∑ B ∈ R, m B*booleanValue b B) = ∑ D ∈ F, b D*moment R m D := by
    calc
      _ = ∑ B ∈ R, ∑ D ∈ F, m B*(b D*(if D ⊆ B then 1 else 0)) := by
        exact sum_congr rfl fun B _ => by rw [ev,mul_sum]
      _ = ∑ D ∈ F, ∑ B ∈ R, m B*(b D*(if D ⊆ B then 1 else 0)) := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro D _
        dsimp [moment]
        rw [mul_sum]
        exact sum_congr rfl fun B _ => by ring
  have lo : (∑ B ∈ K, μ B*max (B.sum w-d-1) 0) - ∑ B ∈ K, μ B*loss B ≤
      ∑ B ∈ K, μ B*booleanValue b B := by
    rw [← sum_sub_distrib]
    exact sum_le_sum fun B hb => by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (loB B hb).2 (mp B hb)
  have hi : (∑ B ∈ P.powerset, ν B*booleanValue b B) ≤
      ∑ B ∈ P.powerset, ν B*max (B.sum w-d) 0 :=
    sum_le_sum fun B hb => mul_le_mul_of_nonneg_left (upB B hb) (np B hb)
  have diff : (∑ B ∈ K, μ B*booleanValue b B) -
      (∑ B ∈ P.powerset, ν B*booleanValue b B) ≤
      ∑ D ∈ F, (3:ℝ)^D.card*|moment K μ D-moment P.powerset ν D| := by
    rw [pair,pair,← sum_sub_distrib]
    apply sum_le_sum
    intro D hd
    rw [← mul_sub]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (box D hd) (abs_nonneg _))
  linarith only [lo,hi,diff]

end

end Erdos708
