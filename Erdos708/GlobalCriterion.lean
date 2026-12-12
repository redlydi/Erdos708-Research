import Erdos708.MomentDuality
import Erdos708.FiniteQuota

namespace Erdos708
open Finset
noncomputable section
variable {R D L : Type*} [Fintype R] [Fintype D] [Fintype L]

def quotaPrices (b : L → ℝ) (m : ℝ) : Set (L → ℝ) :=
  {w | (∀ i ∈ (univ : Finset L), 0 ≤ w i ∧ w i ≤ 1) ∧ (∑ i, b i * w i) ≤ m}

private theorem quota_convex (b : L → ℝ) (m : ℝ) : Convex ℝ (quotaPrices b m) := by
  intro w hw u hu a d ha hd ad
  constructor
  · intro i hi
    have x := hw.1 i hi
    have y := hu.1 i hi
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    constructor
    · exact add_nonneg (mul_nonneg ha x.1) (mul_nonneg hd y.1)
    · simpa [ad] using add_le_add (mul_le_mul_of_nonneg_left x.2 ha)
        (mul_le_mul_of_nonneg_left y.2 hd)
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,mul_left_comm (b _) a,
      mul_left_comm (b _) d,sum_add_distrib,← mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hw.2 ha)
      (mul_le_mul_of_nonneg_left hu.2 hd)).trans_eq (by rw [← add_mul,ad,one_mul])

def sourcePrice (B : R → L → ℝ) (t s : R → ℝ) (w : L → ℝ) :=
  ∑ r, s r * (t r + maskEval B w r - 2)

def targetHinge (B : R → L → ℝ) (t : R → ℝ) (w : L → ℝ) (r : R) :=
  max (t r + maskEval B w r - 1) 0

def paidCost (B : R → L → ℝ) (t s : R → ℝ) (b : L → ℝ) (m : ℝ) (q : R → ℝ) (l : ℝ) :=
  (∑ r, s r * (t r-2)) + (∑ r, q r * (1-t r)) + l*m +
    ∑ i, max (maskMoment B s i - maskMoment B q i - l*b i) 0

private def pay (B : R → L → ℝ) (t s q : R → ℝ) (w : L → ℝ) :=
  sourcePrice B t s w + ∑ r, q r * (1-(t r + maskEval B w r))

private theorem pay_eq (B : R → L → ℝ) (t s q : R → ℝ) (w : L → ℝ) :
    pay B t s q w = (∑ r, s r * (t r-2)) + (∑ r, q r * (1-t r)) +
      ∑ i, (maskMoment B s i - maskMoment B q i) * w i := by
  unfold pay sourcePrice
  simp only [mul_sub,mul_add,sub_mul,sum_sub_distrib,sum_add_distrib,mask_moment_pairing]
  simp only [mul_comm (maskMoment B _ _) (w _)]
  ring

private theorem pay_quota (B : R → L → ℝ) (t s q : R → ℝ)
    (b : L → ℝ) (hb : 0 ≤ b) (m : ℝ) (hm : 0 ≤ m) (K : ℝ) :
    (∀ w ∈ quotaPrices b m, pay B t s q w ≤ K) ↔
      ∃ l : ℝ, 0 ≤ l ∧ paidCost B t s b m q l ≤ K := by
  obtain ⟨w,l,hw,hl,eq,opt,bd⟩ := finite_quota_duality univ
    (fun i => maskMoment B s i - maskMoment B q i) b (fun i _ => hb i) m hm
  constructor
  · intro h
    refine ⟨l,hl,?_⟩
    have r := h w hw
    dsimp only at eq
    rw [pay_eq,eq] at r
    simpa only [paidCost,add_assoc] using r
  · rintro ⟨r,hr,h⟩ u hu
    rw [pay_eq]
    refine (add_le_add_left (((opt u hu).trans_eq eq).trans (bd r hr)) _).trans ?_
    simpa only [paidCost,add_assoc] using h

/-- Exact inner minimax for a fixed measure on the target masks. A label
has a single price, including when it occurs in several different profiles. -/
theorem shared_hinge_minimax (B : R → L → ℝ) (t s ν : R → ℝ) (hn : 0 ≤ ν)
    (b : L → ℝ) (hb : 0 ≤ b) (m : ℝ) (hm : 0 ≤ m) (K : ℝ) :
    (∀ w ∈ quotaPrices b m,
      sourcePrice B t s w - (∑ r, ν r * targetHinge B t w r) ≤ K) ↔
    ∃ q ∈ Set.Icc 0 ν, ∃ l : ℝ, 0 ≤ l ∧ paidCost B t s b m q l ≤ K := by
  classical
  let g := pay B t s
  have gc (w : L → ℝ) : Continuous (fun q => g q w) :=
    continuous_const.add (continuous_finset_sum _ fun r _ =>
      (continuous_apply r).mul continuous_const)
  have ax (q z : R → ℝ) (w : L → ℝ) (a d : ℝ) (ad : a+d = 1) :
      g (a • q + d • z) w = a*g q w+d*g z w := by
    simp only [g,pay,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,
      mul_assoc,← mul_sum]
    linear_combination -(sourcePrice B t s w)*ad
  have ay (q : R → ℝ) (w u : L → ℝ) (a d : ℝ) (ad : a+d = 1) :
      g q (a • w + d • u) = a*g q w+d*g q u := by
    simp only [g,pay_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,
      mul_left_comm (_ - _) a,mul_left_comm (_ - _) d,sum_add_distrib,← mul_sum]
    linear_combination -((∑ r, s r * (t r-2)) + (∑ r, q r * (1-t r)))*ad
  constructor
  · intro h
    have resp (w : L → ℝ) (hw : w ∈ quotaPrices b m) :
        ∃ q ∈ Set.Icc 0 ν, g q w ≤ K := by
      let q := fun r => if 1 ≤ t r + maskEval B w r then ν r else 0
      have bx (r : R) : 0 ≤ q r ∧ q r ≤ ν r := by
        dsimp [q]
        split <;> simp [show 0 ≤ ν r from hn r]
      refine ⟨q,⟨fun r => (bx r).1,fun r => (bx r).2⟩,?_⟩
      have eq (r : R) : q r * (1-(t r + maskEval B w r)) = -(ν r * targetHinge B t w r) := by
        dsimp [q,targetHinge]
        split
        · next a => rw [max_eq_left (sub_nonneg.mpr a)]; ring
        · next a => simp [max_eq_right (sub_nonpos.mpr (le_of_not_ge a))]
      refine le_trans ?_ (h w hw)
      simp only [g,pay,eq,sum_neg_distrib]
      rw [sub_eq_add_neg]
    obtain ⟨q,hq,upper⟩ := affine_minimax (X := Set.Icc 0 ν) ⟨0,le_rfl,hn⟩
      (convex_Icc _ _) isCompact_Icc (quota_convex b m) g gc ax ay K resp
    exact ⟨q,hq,(pay_quota B t s q b hb m hm K).mp upper⟩
  · rintro ⟨q,hq,h⟩ w hw
    refine le_trans ?_ ((pay_quota B t s q b hb m hm K).mpr h w hw)
    rw [sub_eq_add_neg,← sum_neg_distrib]
    apply add_le_add_left
    apply sum_le_sum
    intro r _
    unfold targetHinge
    have q0 : 0 ≤ q r := hq.1 r
    have qn : q r ≤ ν r := hq.2 r
    rcases le_total (t r+maskEval B w r-1) 0 with a|a
    · rw [max_eq_right a,mul_zero,neg_zero]
      exact mul_nonneg q0 (by linarith)
    · rw [max_eq_left a]
      linarith only [mul_le_mul_of_nonneg_right qn a]


/-- The global criterion (8)–(9), as equivalence of upper bounds for every
real K. R indexes all profile/mask pairs, D all profile/feasible monomial
pairs, and L the shared labels. M is the block inclusion matrix, B the
singleton incidence matrix. Allowing arbitrary real matrices includes these
instances. Bounds c include the constant columns, possibly fixed at zero. -/
theorem global_minimax_criterion (M : R → D → ℝ) (B : R → L → ℝ)
    (c : D → ℝ) (hc : 0 ≤ c) (μ t s : R → ℝ)
    (b : L → ℝ) (hb : 0 ≤ b) (m : ℝ) (hm : 0 ≤ m) (K : ℝ) :
    (∀ w ∈ quotaPrices b m, ∃ x ∈ Set.Icc (-c) c, maskEval M x ≤ targetHinge B t w ∧
      sourcePrice B t s w - (∑ r, μ r * maskEval M x r) ≤ K) ↔
    ∀ ν : R → ℝ, 0 ≤ ν → ∃ q ∈ Set.Icc 0 ν, ∃ l : ℝ, 0 ≤ l ∧
      paidCost B t s b m q l - momentPenalty M c μ ν ≤ K := by
  have minor (w : L → ℝ) := minorant_moment_duality M c hc μ (targetHinge B t w)
    (sourcePrice B t s w - K)
  have inner (ν : R → ℝ) (hn : 0 ≤ ν) := shared_hinge_minimax B t s ν hn b hb m hm
    (K + momentPenalty M c μ ν)
  constructor
  · intro h ν hn
    have resp (w : L → ℝ) (hw : w ∈ quotaPrices b m) :
        sourcePrice B t s w - (∑ r, ν r * targetHinge B t w r) ≤ K + momentPenalty M c μ ν := by
      obtain ⟨x,hx,valid,bd⟩ := h w hw
      have cert := (minor w).mp ⟨x,hx,valid,by linarith only [bd]⟩ ν hn
      linarith only [cert]
    obtain ⟨q,hq,l,hl,cost⟩ := (inner ν hn).mp resp
    exact ⟨q,hq,l,hl,by linarith only [cost]⟩
  · intro h w hw
    have cert (ν : R → ℝ) (hn : 0 ≤ ν) :
        sourcePrice B t s w - K ≤ (∑ r, ν r * targetHinge B t w r) + momentPenalty M c μ ν := by
      obtain ⟨q,hq,l,hl,cost⟩ := h ν hn
      have bd := (inner ν hn).mpr ⟨q,hq,l,hl,by linarith only [cost]⟩ w hw
      linarith only [bd]
    obtain ⟨x,hx,valid,bd⟩ := (minor w).mpr cert
    exact ⟨x,hx,valid,by linarith only [bd]⟩


def minorantCosts (M : R → D → ℝ) (B : R → L → ℝ) (c : D → ℝ)
    (μ t s : R → ℝ) (w : L → ℝ) : Set ℝ :=
  {z | ∃ x ∈ Set.Icc (-c) c, maskEval M x ≤ targetHinge B t w ∧
    z = sourcePrice B t s w - (∑ r, μ r * maskEval M x r)}

def extensionCosts (M : R → D → ℝ) (B : R → L → ℝ) (c : D → ℝ)
    (μ t s : R → ℝ) (b : L → ℝ) (m : ℝ) (ν : R → ℝ) : Set ℝ :=
  {z | ∃ q ∈ Set.Icc 0 ν, ∃ l : ℝ, 0 ≤ l ∧ z = paidCost B t s b m q l - momentPenalty M c μ ν}

omit [Fintype R] in
private theorem eval_cont (M : R → D → ℝ) (r : R) :
    Continuous (fun x => maskEval M x r) :=
  continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const

private theorem source_cont (B : R → L → ℝ) (t s : R → ℝ) :
    Continuous (sourcePrice B t s) :=
  continuous_finset_sum _ fun r _ => continuous_const.mul
    ((continuous_const.add (eval_cont B r)).sub continuous_const)

private theorem quota_compact (b : L → ℝ) (m : ℝ) : IsCompact (quotaPrices b m) := by
  have eq : quotaPrices b m = Set.Icc 0 1 ∩ {w | (∑ i, b i*w i) ≤ m} := by
    ext w
    constructor
    · intro h
      exact ⟨⟨fun i => (h.1 i (mem_univ _)).1,fun i => (h.1 i (mem_univ _)).2⟩,h.2⟩
    · intro h
      exact ⟨fun i _ => ⟨h.1.1 i,h.1.2 i⟩,h.2⟩
  rw [eq]
  exact isCompact_Icc.inter_right (isClosed_le (continuous_finset_sum _ fun i _ =>
    continuous_const.mul (continuous_apply i)) continuous_const)

private theorem quota_nonempty (b : L → ℝ) (m : ℝ) (hm : 0 ≤ m) :
    (quotaPrices b m).Nonempty := ⟨0,by simp [quotaPrices,hm]⟩

private theorem minorant_zero (M : R → D → ℝ) (B : R → L → ℝ) (c : D → ℝ) (hc : 0 ≤ c)
    (μ t s : R → ℝ) (w : L → ℝ) : sourcePrice B t s w ∈ minorantCosts M B c μ t s w :=
  ⟨0,⟨neg_nonpos.mpr hc,hc⟩,fun r => by simp [maskEval,targetHinge],by simp [maskEval]⟩

theorem minorant_minimum (M : R → D → ℝ) (B : R → L → ℝ) (c : D → ℝ) (hc : 0 ≤ c)
    (μ t s : R → ℝ) (w : L → ℝ) :
    IsLeast (minorantCosts M B c μ t s w) (sInf (minorantCosts M B c μ t s w)) := by
  let X := Set.Icc (-c) c ∩ {x | maskEval M x ≤ targetHinge B t w}
  have cl : IsClosed {x | maskEval M x ≤ targetHinge B t w} :=
    isClosed_le (continuous_pi (eval_cont M)) continuous_const
  have compact : IsCompact X := isCompact_Icc.inter_right cl
  have ne : X.Nonempty := ⟨0,⟨neg_nonpos.mpr hc,hc⟩,fun r => by simp [maskEval,targetHinge]⟩
  let f := fun x => sourcePrice B t s w - (∑ r, μ r * maskEval M x r)
  have cf : Continuous f := continuous_const.sub (continuous_finset_sum _ fun r _ =>
    continuous_const.mul (eval_cont M r))
  obtain ⟨x,hx,opt⟩ := compact.exists_isMinOn ne cf.continuousOn
  have least : IsLeast (minorantCosts M B c μ t s w) (f x) := by
    refine ⟨⟨x,hx.1,hx.2,rfl⟩,?_⟩
    rintro _ ⟨y,hy,valid,rfl⟩
    exact opt ⟨hy,valid⟩
  rw [least.csInf_eq]
  exact least

theorem extension_minimum (M : R → D → ℝ) (B : R → L → ℝ) (c : D → ℝ)
    (μ t s ν : R → ℝ) (hn : 0 ≤ ν) (b : L → ℝ) (hb : 0 ≤ b) (m : ℝ) (hm : 0 ≤ m) :
    let S := extensionCosts M B c μ t s b m ν
    IsLeast S (sInf S) := by
  let f := fun w => sourcePrice B t s w - (∑ r, ν r * targetHinge B t w r)
  have cf : Continuous f := (source_cont B t s).sub (continuous_finset_sum _ fun r _ =>
    continuous_const.mul (((continuous_const.add (eval_cont B r)).sub continuous_const).max
      continuous_const))
  obtain ⟨w,hw,opt⟩ := (quota_compact b m).exists_isMaxOn (quota_nonempty b m hm) cf.continuousOn
  have least : IsLeast (extensionCosts M B c μ t s b m ν) (f w - momentPenalty M c μ ν) := by
    obtain ⟨q,hq,l,hl,cost⟩ := (shared_hinge_minimax B t s ν hn b hb m hm (f w)).mp
      (fun _ hx => opt hx)
    constructor
    · refine ⟨q,hq,l,hl,?_⟩
      have rev : f w ≤ paidCost B t s b m q l := (shared_hinge_minimax B t s ν hn b hb m hm
        _).mpr ⟨q,hq,l,hl,le_rfl⟩ w hw
      rw [le_antisymm rev cost]
    · rintro _ ⟨q',hq',l',hl',rfl⟩
      exact sub_le_sub_right ((shared_hinge_minimax B t s ν hn b hb m hm _).mpr ⟨q',hq',l',hl',le_rfl⟩ w hw) _
  dsimp only
  rw [least.csInf_eq]
  exact least

/-- Equality of the two global suprema, with actual minima in both
expressions. In the absence of a quota take b = 0 and m = 0. -/
theorem global_minimax_value (M : R → D → ℝ) (B : R → L → ℝ)
    (c : D → ℝ) (hc : 0 ≤ c) (μ t s : R → ℝ)
    (b : L → ℝ) (hb : 0 ≤ b) (m : ℝ) (hm : 0 ≤ m) :
    sSup ((fun w => sInf (minorantCosts M B c μ t s w)) '' quotaPrices b m) =
    sSup ((fun ν => sInf (extensionCosts M B c μ t s b m ν)) '' Set.Ici 0) := by
  let U := (fun w => sInf (minorantCosts M B c μ t s w)) '' quotaPrices b m
  let V := (fun ν => sInf (extensionCosts M B c μ t s b m ν)) '' Set.Ici 0
  have same (K : ℝ) : K ∈ upperBounds U ↔ K ∈ upperBounds V := by
    have crit := global_minimax_criterion M B c hc μ t s b hb m hm K
    constructor
    · intro up
      have resp (w : L → ℝ) (hw : w ∈ quotaPrices b m) := up (show
        sInf (minorantCosts M B c μ t s w) ∈ U from ⟨w,hw,rfl⟩)
      rintro _ ⟨ν,hν,rfl⟩
      obtain ⟨q,hq,l,hl,cost⟩ := crit.mp (fun w hw => by
        obtain ⟨x,hx,v,eq⟩ := (minorant_minimum M B c hc μ t s w).1
        exact ⟨x,hx,v,eq.symm.le.trans (resp w hw)⟩) ν hν
      exact ((extension_minimum M B c μ t s ν hν b hb m hm).2 ⟨q,hq,l,hl,rfl⟩).trans cost
    · intro up
      rintro _ ⟨w,hw,rfl⟩
      obtain ⟨x,hx,v,cost⟩ := crit.mpr (fun ν hν => by
        obtain ⟨q,hq,l,hl,eq⟩ := (extension_minimum M B c μ t s ν hν b hb m hm).1
        exact ⟨q,hq,l,hl,eq.symm.le.trans (up ⟨ν,hν,rfl⟩)⟩) w hw
      exact ((minorant_minimum M B c hc μ t s w).2 ⟨x,hx,v,rfl⟩).trans cost
  have un : U.Nonempty := (quota_nonempty b m hm).image _
  have vn : V.Nonempty := (Set.nonempty_Ici).image _
  obtain ⟨a,ha⟩ := ((quota_compact b m).image (source_cont B t s)).bddAbove
  have ua : a ∈ upperBounds U := by
    rintro _ ⟨w,hw,rfl⟩
    exact ((minorant_minimum M B c hc μ t s w).2
      (minorant_zero M B c hc μ t s w)).trans (ha ⟨w,hw,rfl⟩)
  have u := isLUB_csSup un ⟨a,ua⟩
  have v := isLUB_csSup vn ⟨a,(same a).mp ua⟩
  exact le_antisymm (u.2 ((same _).mpr v.1)) (v.2 ((same _).mp u.1))

end
end Erdos708
