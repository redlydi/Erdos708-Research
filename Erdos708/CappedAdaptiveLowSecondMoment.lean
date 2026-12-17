import Erdos708.CappedAdaptiveLowPairNormalized
import Erdos708.CappedAdaptiveLowExactLower
import Erdos708.CappedActualLowRootRow
import Erdos708.CappedActualAggregateRootCredit
import Erdos708.CappedActualAggregateSecondMoment

namespace Erdos708
open Finset Filter Real
noncomputable section

/-- §7: normalized whole second moment for actual low-rank families.
The family is allowed to have short pairwise quotient windows. -/
theorem capped_actual_adaptive_low_second_moment (D : ℝ) (Dn : 0≤D) :
    ∃ Bp : ℝ, 0<Bp ∧
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let ell := cappedAdaptiveEll M A
      let U := cappedAdaptiveU M A
      ∀ (s h r : ℕ) (q : ℕ×ℕ) (P : Finset (ℕ×ℕ)) (F : Finset (Finset (ℕ×ℕ))),
      0<h → 0<r → (r:ℝ)≤D*log ell → q∈P →
      (∀ a∈P, a.1.Prime ∧ U<a.1 ∧ 0<a.2) →
      (∀ p : ℕ, p.Prime → p∣h → p≤U) →
      (M:ℝ)^(1/5:ℝ)≤(M:ℝ)/h →
      (∑ a∈P,1/(cappedActualAtomValue a:ℝ))≤log 8+2*log ell+10/log 2+2 →
      (∀ E∈F, E⊆P ∧ E.card≤r ∧ q∈E ∧
        (E.prod cappedActualAtomValue)^2≤(M/h)*cappedActualAtomValue q ∧
        (E.prod cappedActualAtomValue)^3≤(M/h)^2 ∧
        Set.InjOn Prod.fst (↑E : Set (ℕ×ℕ))) →
      let V := ∏ p∈primesTo U, (1-1/(p:ℝ))
      let banks := fun E : Finset (ℕ×ℕ) =>
        cappedActualExactBank s M (h*E.prod cappedActualAtomValue) U
      let S := ((M:ℝ)/h*V)*∑ E∈F, (1:ℝ)/(E.prod cappedActualAtomValue:ℕ)
      ((1/4:ℝ)*S)^2≤((F.biUnion banks).card:ℝ)*((Bp*ell^(D*log 2+3))*S) := by
  obtain ⟨Bp,bpp,rowBudget⟩ := capped_actual_adaptive_low_pair_normalized D Dn
  refine ⟨Bp,bpp,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),rowBudget,capped_actual_adaptive_bank_geometry,
    capped_low_rank_room_eventually D Dn,capped_actual_adaptive_low_boundary_scales,
    capped_actual_adaptive_low_exact_bank_lower] with M hm budget geom ar scales low
  intro A range lower ell U s h r q P F hp rp rb qp pr smooth retained mb fam V banks S
  let v := cappedActualAtomValue
  let N := (M:ℝ)/h
  let H := N*V
  let μ := ∑ a∈P,1/(v a:ℝ)
  let L := log (M:ℝ)
  let Z := ⌊exp (L/(60*(r:ℝ)))⌋₊
  let K := 6+2*log 4+16/log 2
  have mp : 0<M := by omega
  have mr : (0:ℝ)<M := Nat.cast_pos.mpr mp
  have hr : (0:ℝ)<h := Nat.cast_pos.mpr hp
  have Hu := (geom A range lower (cappedAdaptivePZero M A) le_rfl).1
  have lu := (geom A range lower (cappedAdaptivePZero M A) le_rfl).2.1
  have lUp : 0<log (U:ℝ) := by linarith only [lu]
  have room := ar A range r rp rb
  let L' := L/5
  have room' : 2≤L'/(12*(r:ℝ)) := by convert room using 1; dsimp [L']; ring
  obtain ⟨z,_,lz,_⟩ := slow_low_rank_integer_cutoffs L' (exp (L'/6)) r rp room' le_rfl
  have Zeq : ⌊exp (L'/(12*(r:ℝ)))⌋₊=Z := by congr 2; dsimp [L']; ring
  rw [Zeq] at z lz
  have Zroom : L/(120*(r:ℝ))≤log (Z:ℝ) := by convert lz using 1; dsimp [L']; ring
  have b := budget A range lower r Z μ z rb Zroom rp mb
  change (72/log (U:ℝ))*(2:ℝ)^r*exp μ +
    (144/log 2)*(2*K/log (Z:ℝ))*exp μ*(1+log ((Nat.log 2 U:ℝ)+1)) ≤
      V*Bp*ell^(D*log 2+3) at b
  have vp (a : ℕ×ℕ) (ap : a∈P) : 0<v a := pow_pos (pr a ap).1.pos _
  have ep (E : Finset (ℕ×ℕ)) (eF : E∈F) : 0<E.prod v := prod_pos (fun p pp => vp p ((fam E eF).1 pp))
  have Np : 0<N := div_pos mr hr
  have divle : ((M/h:ℕ):ℝ)≤N := by
    apply (le_div_iff₀ hr).mpr
    exact_mod_cast Nat.div_mul_le_self M h
  have cube (E : Finset (ℕ×ℕ)) (eF : E∈F) : ((E.prod v:ℕ):ℝ)^3≤N^2 :=
    (by exact_mod_cast (fam E eF).2.2.2.2.1 :
      ((E.prod v:ℕ):ℝ)^3≤((M/h:ℕ):ℝ)^2).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) divle 2)
  have qc (E : Finset (ℕ×ℕ)) (eF : E∈F) : v q≤E.prod v :=
    Nat.le_of_dvd (ep E eF) (dvd_prod_of_mem _ (fam E eF).2.2.1)
  have exactLow (E : Finset (ℕ×ℕ)) (eF : E∈F) :
      (1/4:ℝ)*(H/(E.prod v:ℕ))≤((banks E).card:ℝ) := by
    have single := low A range lower s h (E.prod v) hp (ep E eF) retained (cube E eF)
    change (1/4:ℝ)*((M:ℝ)/↑(h*E.prod v)*V)≤((banks E).card:ℝ) at single
    apply le_trans ?_ single
    dsimp [H,N]
    push_cast
    apply le_of_eq
    ring
  have row (E : Finset (ℕ×ℕ)) (eF : E∈F) :
      (∑ X∈F, ((banks E∩banks X).card:ℝ))≤(Bp*ell^(D*log 2+3))*(H/(E.prod v:ℕ)) := by
    have sc := (scales A range h (E.prod v) (v q) hp (vp q qp) (qc E eF) retained (cube E eF)).1
    have bound := capped_actual_low_rank_original_anchor_row s M h U r P E F q mp hp Hu rp smooth pr eF
      (by
        intro X xF
        obtain ⟨sub,rank,root,sq,_,ix⟩ := fam X xF
        exact ⟨sub,root,rank,ix,(by exact_mod_cast sq :
          ((X.prod v:ℕ):ℝ)^2≤((M/h:ℕ):ℝ)*(v q:ℝ)).trans
            (mul_le_mul_of_nonneg_right divle (Nat.cast_nonneg _))⟩) sc room
    let d := E.prod v
    let t := (E.erase q).prod v
    have deq : d=t*v q := (prod_erase_mul E v (fam E eF).2.2.1).symm
    have cle : (E.erase q).card≤r := (card_erase_le).trans (fam E eF).2.1
    have mono : (2:ℝ)^(E.erase q).card≤(2:ℝ)^r := pow_le_pow_right₀ (by norm_num) cle
    change (∑ X∈F, ((banks E∩banks X).card:ℝ)) ≤
      (72*(N/(v q:ℝ))/log U)*((2:ℝ)^(E.erase q).card*exp μ/(t:ℝ)) +
      ((144/log 2)*(N/(d:ℝ)))*((2*K/log Z)*exp μ)*(1+log ((Nat.log 2 U:ℝ)+1)) at bound
    have grow := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right mono (exp_pos μ).le) (Nat.cast_nonneg t))
      (show 0≤72*(N/(v q:ℝ))/log U by positivity)
    have eqL : (72*(N/(v q:ℝ))/log U)*((2:ℝ)^r*exp μ/(t:ℝ))=
        (N/(d:ℝ))*((72/log (U:ℝ))*(2:ℝ)^r*exp μ) := by
      rw [deq,Nat.cast_mul]
      ring
    calc
      _ ≤ _ := bound.trans (add_le_add_right grow _)
      _ = (N/(d:ℝ))*((72/log (U:ℝ))*(2:ℝ)^r*exp μ+
          (144/log 2)*(2*K/log (Z:ℝ))*exp μ*(1+log ((Nat.log 2 U:ℝ)+1))) := by rw [eqL]; ring
      _ ≤ (N/(d:ℝ))*(V*Bp*ell^(D*log 2+3)) := mul_le_mul_of_nonneg_left b (by positivity)
      _ = _ := by dsimp [H,d]; ring
  exact capped_actual_aggregate_second_moment F s M h U (1/4:ℝ) (Bp*ell^(D*log 2+3))
    (by norm_num) hp ep exactLow row

end
end Erdos708
