import Erdos708.CappedActualProfileBridge
import Erdos708.CappedAdaptiveHighRankExclusion
import Erdos708.CappedAdaptiveUnsaturatedBudget

namespace Erdos708
open Finset Filter Real
noncomputable section

/-- §7 (15): the actual unsaturated target hinge is O(n ell). -/
theorem capped_actual_adaptive_unsaturated_order :
    ∃ C : ℝ, 0<C ∧
    ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (A : Finset ℕ) (z : ℕ→ℝ),
      A ⊆ window 0 M → A.Nonempty →
      (∀ p ∈ primesTo M, 0≤z p ∧ z p≤1) →
      0≤objective A (window s M) (cappedActualLoad M z) →
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let U := cappedAdaptiveU M A
      (∑ b ∈ (window s M).filter (fun b => cappedActualLoad M z (slowActualProfile U b)<1),
        max (cappedActualLoad M z b-1) 0) ≤ C*(A.card:ℝ)*cappedAdaptiveEll M A := by
  obtain ⟨Cut,cp,tail⟩ := capped_actual_adaptive_high_rank_exclusion 1 1 zero_lt_one le_rfl zero_lt_one
  refine ⟨Cut+7,by positivity,?_⟩
  have dt : Tendsto (fun M : ℕ => log (log (M:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have et := tendsto_log_atTop.comp dt
  filter_upwards [eventually_ge_atTop (2:ℕ),dt.eventually_ge_atTop (1:ℝ),et.eventually_ge_atTop (1:ℝ),
    capped_actual_adaptive_V_budget 1 zero_lt_one,capped_actual_adaptive_unsaturated_budget 1 zero_lt_one,tail]
    with M hm d1 e1 vb balance highRank
  intro s A z src ne pr good high low U
  let B := cappedAdaptiveB M A
  let ell := cappedAdaptiveEll M A
  let C := cappedAdaptiveRankConstant
  let X := cappedActualLoad M z
  let g b := max (X b-1) 0
  let f b := cappedActualLoad U z (cappedAdaptiveSmoothPart U b)
  let r b := ((cappedActualExternalAtoms M U b).card:ℝ)
  let R := A.filter (fun a => cappedAdaptiveOmega M a≤C*B ∧
    (cappedAdaptiveSmoothPart U a:ℝ)≤exp ((4/5:ℝ)*log (M:ℝ)))
  let AS := R.filter (fun a => 1≤f a)
  let AU := R.filter (fun a => f a<1)
  let I := window s M
  let BU := I.filter (fun b => f b<1)
  let H := AU.filter (fun b => Cut*ell≤r b ∧ 3<X b)
  let G := AU\H
  have Bp : 0<B := zero_lt_one.trans_le (d1.trans (le_max_right _ _))
  have ell1 : 1≤ell := e1.trans (log_le_log (zero_lt_one.trans_le d1) (le_max_right _ _))
  have ell0 : 0≤ell := zero_le_one.trans ell1
  have mr : (0:ℝ)<M := Nat.cast_pos.mpr (by omega)
  have lp : 0<log (M:ℝ) := log_pos (by exact_mod_cast (show 1<M by omega))
  have Vle : cappedAdaptiveV M A≤log (M:ℝ) := (div_le_one lp).mp (vb A high)
  have um : U≤M := by
    have le : (U:ℝ)≤exp (log (M:ℝ)) :=
      (Nat.floor_le (exp_pos (cappedAdaptiveV M A)).le).trans (exp_le_exp.mpr Vle)
    rw [exp_log mr] at le
    exact_mod_cast le
  have req (b : ℕ) (bp : 0<b) : X (slowActualProfile U b)=f b := by
    rw [capped_actual_profile_eq_smooth U b bp]
    exact capped_actual_smooth_profile_load_equal M U b um z
  have Hsub : H⊆AU := filter_subset _ _
  have AUsub : AU⊆A := (filter_subset _ _).trans (filter_subset _ _)
  have Hsmall : (∑ b ∈ H, X b) ≤ (A.card:ℝ) := by
    have hh := highRank s A z src ne pr good high low H (Hsub.trans AUsub)
    change (∑ b ∈ H, X b)≤(A.card:ℝ)
    apply (by simpa only [one_mul] using hh : _)
    intro b hb
    obtain ⟨hbU,hk,hl⟩ := mem_filter.mp hb
    obtain ⟨hr,hu⟩ := mem_filter.mp hbU
    have bp := (mem_Ioc.mp (src (AUsub hbU))).1
    exact ⟨hk,(mem_filter.mp hr).2.1,(req b bp).trans_lt hu,by change (2+1:ℝ)<X b; linarith only [hl]⟩
  have Gsub : G⊆AU := sdiff_subset
  have Gbound : (∑ b ∈ G, X b) ≤ ((Cut+3)*ell)*(A.card:ℝ) := by
    calc
      _ ≤ ∑ _b ∈ G, (Cut+3)*ell := by
        apply sum_le_sum
        intro b gb
        obtain ⟨bu,nh⟩ := mem_sdiff.mp gb
        by_cases small : X b≤3
        · exact small.trans (by nlinarith only [ell1,cp,ell0])
        · have rk : r b<Cut*ell := lt_of_not_ge (fun rr => nh (mem_filter.mpr ⟨bu,rr,lt_of_not_ge small⟩))
          have bp := (mem_Ioc.mp (src (AUsub bu))).1
          let h := slowActualProfile U b
          obtain ⟨_,divs,_,clean⟩ := slowActualProfile_spec U b bp
          have dec : X b=f b+(cappedActualExternalAtoms M U b).sum (cappedActualAtomPrice z) := by
            change cappedActualLoad M z b=f b+(cappedActualExternalAtoms M U b).sum (cappedActualAtomPrice z)
            rw [capped_actual_small_external_load M U b z,
              capped_actual_profile_small_load M U b (slowActualProfile U b) z um bp divs clean,
              capped_actual_profile_eq_smooth U b bp]
          have ext : (cappedActualExternalAtoms M U b).sum (cappedActualAtomPrice z)≤r b :=
            (sum_le_sum (fun p _ => min_le_right (z p.1*(p.2:ℝ)) (1:ℝ))).trans_eq (by simp [r])
          have lt := (mem_filter.mp bu).2
          nlinarith only [dec,ext,lt,rk,ell1]
      _ = ((Cut+3)*ell)*(G.card:ℝ) := by simp [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (Gsub.trans AUsub))) (by positivity)
  have total : (∑ b ∈ AU, X b) ≤ ((Cut+3)*ell+1)*(A.card:ℝ) := by
    rw [← sum_sdiff (f:=X) Hsub]
    linarith only [Gbound,Hsmall]
  have pay : (∑ b ∈ BU, g b) ≤ 2*(AS.card:ℝ)+(∑ a ∈ AU,X a)+(A.card:ℝ) := by
    simpa only [one_mul] using balance s A z src ne pr good high low
  have ASle : (AS.card:ℝ)≤A.card := Nat.cast_le.mpr (card_le_card ((filter_subset _ _).trans (filter_subset _ _)))
  have eq : I.filter (fun b => X (slowActualProfile U b)<1)=BU := by
    ext b
    constructor
    · intro h
      obtain ⟨hb,r⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hb,(req b ((Nat.zero_le s).trans_lt (mem_Ioc.mp hb).1)).symm.trans_lt r⟩
    · intro h
      obtain ⟨hb,r⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hb,(req b ((Nat.zero_le s).trans_lt (mem_Ioc.mp hb).1)).trans_lt r⟩
  change (∑ b ∈ I.filter (fun b => X (slowActualProfile U b)<1),g b)≤_
  rw [eq]
  nlinarith only [pay,ASle,total,mul_le_mul_of_nonneg_right ell1 (Nat.cast_nonneg (α:=ℝ) A.card)]

end
end Erdos708
