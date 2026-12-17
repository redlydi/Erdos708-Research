import Erdos708.CappedAdaptiveProfilePremise
import Erdos708.CappedActualUnsaturatedMarker
import Erdos708.SlowActualExactStatement

namespace Erdos708
open Finset Filter Real
noncomputable section

private theorem fixedRegularList (S : Finset ℕ) (z : ℕ → ℝ) :
    ∃ L : List ℕ, (∀ a∈L, a∈S) ∧ L.prod=S.prod id ∧ (L.map z).sum=S.sum z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp,by simp⟩
  | @insert p S hp ih =>
    obtain ⟨L,mem,prod,sum⟩ := ih
    refine ⟨p::L,?_,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with h|h
      · exact h ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (mem a h)
    · rw [List.prod_cons,prod,prod_insert hp,id_eq]
    · rw [List.map_cons,List.sum_cons,sum,sum_insert hp]

set_option maxHeartbeats 1500000 in
/-- §9: the expanded-unsaturated transfer specialized to the actual
regular price band and the exact fixed-profile partition. -/
theorem capped_actual_unsaturated_transfer (β τ : ℝ)
    (bp : 0<β) (b1 : β<1) (tn : 0≤τ) :
    CappedActualUnsaturatedTransfer β τ := by
  classical
  filter_upwards [capped_eventual_actual_unsaturated_source_transfer β bp b1,
    capped_actual_adaptive_small_rare_cutoff,eventually_ge_atTop (2:ℕ)] with M pay cutoff hm
  intro A high low U κ s h G z E P T c I Sg B Y Y₀ expanded um up hp c1 stay sm pr ex marker second gw data
  have lower : (log (log (log (M:ℝ))))^2≤cappedAdaptiveT M A := by
    have d := sq_nonneg (log (log (log (M:ℝ))))
    nlinarith only [d,low]
  have mr : (0:ℝ)<M := Nat.cast_pos.mpr (by omega)
  have tEq : ((M:ℝ)/h)^(1/3:ℝ)=T := by
    change ((M:ℝ)/h)^(1/3:ℝ)=exp (log ((M:ℝ)/h)/3)
    rw [rpow_def_of_pos (div_pos mr (Nat.cast_pos.mpr hp))]
    congr 1
    ring
  have pz : T≥cappedAdaptivePZero M A := cutoff A high low h hp stay
  let R := P\E
  have rData : ∀ q∈R, q∈primesTo M ∧ U<q ∧ q∉E ∧ κ<z q := by
    intro q qr
    obtain ⟨qp,qe⟩ := mem_sdiff.mp qr
    obtain ⟨qm,qu,qκ⟩ := mem_filter.mp qp
    exact ⟨qm,qu,qe,qκ⟩
  have rSecond : ∀ p∈R, ∀ q∈R, ∀ J : Finset ℕ,
      J⊆R → (∀ a∈J, a≤q) → p*J.prod id*q≤M → z p+J.sum z≤1+τ := by
    intro p pp q _ J js jq fits
    obtain ⟨L,mem,pEq,sEq⟩ := fixedRegularList J z
    have r := second p q L pp (fun a ha => ⟨js (mem a ha),jq a (mem a ha)⟩)
      (by rwa [pEq])
    rwa [sEq] at r
  have sameI : (window s M).filter (fun b => slowActualProfile U b=h ∧ expanded b<1) =
      I.filter (fun b => expanded b<1) := by
    unfold I
    rw [filter_filter]
    ext b
    simp only [mem_filter]
    constructor <;> (rintro ⟨bw,he,hu⟩; refine ⟨bw,?_,hu⟩) <;>
      simpa only [capped_actual_profile_eq_smooth U b ((Nat.zero_le s).trans_lt (mem_Ioc.mp bw).1)] using he
  have proofs (a : ℕ) (ha : a∈G) :
      (((Sg a).filter (fun u => u.1∉E ∧ u.2=1)).image Prod.fst)⊆R := by
    intro q hq
    obtain ⟨u,hu,eq⟩ := mem_image.mp hq
    obtain ⟨us,notE,unit⟩ := mem_filter.mp hu
    obtain ⟨ext,significant⟩ := mem_filter.mp us
    obtain ⟨atm,rough⟩ := mem_filter.mp ext
    have pm := (mem_cappedActualAtoms M a u).mp atm
    have zid : cappedActualAtomPrice z u=z u.1 := by
      unfold cappedActualAtomPrice
      rw [unit,Nat.cast_one,mul_one,min_eq_left (pr u.1 pm.1).2]
    rw [zid] at significant
    exact eq ▸ mem_sdiff.mpr ⟨mem_filter.mpr ⟨pm.1,rough,significant⟩,notE⟩
  have result := pay A high lower s h E R G κ τ z hp up um tn sm pr ex marker rData rSecond
  rw [tEq] at result
  specialize result pz
  change ((∀ a∈G, a∈window 0 M ∧ slowActualProfile U a=h ∧
    ((Sg a).filter (fun p => p.1∈E ∨ p.2≠1)).card≤1 ∧ B a=∅ ∧
    (((Sg a).filter (fun u => u.1∉E ∧ u.2=1)).image Prod.fst)⊆R ∧
    expanded a<1 ∧ 2<Y a) → (∑ a∈G,max (Y a-2) 0)≤((1+β)/(1-β))*
      (∑ b∈(window s M).filter (fun b => slowActualProfile U b=h ∧ expanded b<1),
        max (Y₀ b-1) 0)+τ*(G.card:ℝ)) at result
  rw [sameI] at result
  apply result
  intro a ha
  obtain ⟨he,one,noLarge,unsat,over⟩ := data a ha
  exact ⟨gw ha,he,one,noLarge,proofs a ha,unsat,over⟩

/-- The preceding source capped-atom theorem, uniform in the full
adaptive upper range used by the slowly vanishing density argument. -/
theorem capped_actual_adaptive_upper_dual (ε : ℝ) (ep : 0<ε) :
    ∃ R : ℝ, 1≤R ∧
      ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (B : Finset ℕ) (z : ℕ→ℝ),
        B⊆window 0 M → B.Nonempty →
        (∀ p∈primesTo M, 0≤z p ∧ z p≤1) →
        cappedAdaptiveT M B≤(3/10:ℝ)*log (M:ℝ) →
        R^2*(log (log (log (M:ℝ))))^2≤cappedAdaptiveT M B →
        objective B (window s M) (cappedActualLoad M z)≤(2+ε)*(B.card:ℝ) := by
  refine capped_actual_adaptive_upper_from_profiles ?_ ε ep
  intro a ap a1
  have bp : 0<a/12 := by positivity
  have b1 : a/12<1 := by linarith only [a1]
  have tn : 0≤a/2 := by positivity
  have t1 : a/2≤1 := by linarith only [a1]
  exact capped_actual_profile_premise_of_unsaturated a a (a/2) (a/12) ap bp b1 tn t1
    (by linarith) (capped_actual_unsaturated_transfer (a/12) (a/2) bp b1 tn)

/-- §11, original near-dense integer consequence: independent thresholds
for source size and deficit, uniform over shifts and admissible sources. -/
theorem slow_actual_near_dense_integer_cover (ε : ℝ) (ep : 0<ε) :
    ∃ n₀ : ℕ, ∃ t₀ : ℝ, ∀ (s M : ℕ) (A : Finset ℕ),
      A⊆window 0 M → n₀≤A.card →
      t₀≤log ((M:ℝ)/A.card) → log ((M:ℝ)/A.card)≤2*log (log (M:ℝ)) →
      (tau A (window s M):ℝ)≤(2+ε)*(A.card:ℝ) := by
  exact slow_actual_near_dense_cover_of_adaptive capped_actual_adaptive_upper_dual ε ep

end
end Erdos708
