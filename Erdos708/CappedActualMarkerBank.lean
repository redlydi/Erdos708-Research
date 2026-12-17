import Erdos708.CappedActualAssembly
import Erdos708.CappedAdaptiveRelativeBanks

namespace Erdos708
open Finset Filter Real
noncomputable section

def cappedMarkerBankAtoms (M U K : ℕ) (E D : Finset ℕ) : Finset (ℕ×ℕ) :=
  (((E ∩ primesTo M).filter (fun p => U < p ∧ p ∉ D ∧ p ≤ K)).image (fun p => (p,1))) ∪
  (((primesTo M).filter (fun p => U < p ∧ p ∉ D ∧ p^2 ≤ K)).image (fun p => (p,2)))

theorem capped_marker_bank_data (M U K k : ℕ) (E D : Finset ℕ)
    (kp : 0 < k) (fac : k.primeFactors ⊆ D) (size : (K:ℝ) ≤ (M:ℝ)/k) :
    ∀ x ∈ cappedMarkerBankAtoms M U K E D,
      x.1.Prime ∧ U<x.1 ∧ 0<x.2 ∧ k.Coprime (x.1^x.2) ∧
        1 ≤ (M:ℝ)/↑(k*(x.1^x.2):ℕ) := by
  classical
  have aux (p j : ℕ) (hp : p.Prime) (hu : U<p) (hD : p∉D) (hj : 0<j) (hK : p^j≤K) :
      p.Prime ∧ U<p ∧ 0<j ∧ k.Coprime (p^j) ∧
        1 ≤ (M:ℝ)/↑(k*(p^j):ℕ) := by
    have nd : ¬p∣k := fun h => hD (fac (Nat.mem_primeFactors.mpr ⟨hp,h,kp.ne'⟩))
    have co : k.Coprime p := (hp.coprime_iff_not_dvd.mpr nd).symm
    have k0 : (0:ℝ)<k := Nat.cast_pos.mpr kp
    have H := (le_div_iff₀ k0).mp size
    refine ⟨hp,hu,hj,co.pow_right _,(le_div_iff₀ (by exact_mod_cast Nat.mul_pos kp (pow_pos hp.pos j))).mpr ?_⟩
    rw [one_mul,Nat.cast_mul,mul_comm (k:ℝ)]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hK) k0.le).trans H
  intro x hx
  rcases mem_union.mp hx with hx|hx
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨hp,hU,hD,hK⟩ := mem_filter.mp hp
    exact aux p 1 (mem_filter.mp (mem_inter.mp hp).2).2 hU hD (by decide) (by simpa using hK)
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨hp,hU,hD,hK⟩ := mem_filter.mp hp
    exact aux p 2 (mem_filter.mp hp).2 hU hD (by decide) hK

theorem capped_marker_bank_forces_first (M U b : ℕ) (κ T : ℝ) (z : ℕ → ℝ)
    (E Q : Finset ℕ) (e : ℕ×ℕ) (bp : 0<b)
    (extE : ∀ p ∈ E, p ∈ primesTo M ∧ U<p)
    (he : e ∈ cappedAssemblySmallRareAtoms M U b κ T z E)
    (regular : ∀ q ∈ Q, q ∉ E ∧ b.factorization q=1)
    (avoid : ∀ u ∈ cappedMarkerBankAtoms M U (cappedActualAtomValue e) E (insert e.1 Q),
      ¬u.1^u.2 ∣ b) :
    cappedAssemblyFirstRare M U b κ T z E = some e := by
  classical
  have spec := capped_actual_first_rare_spec M U b κ T z E
  cases h : cappedAssemblyFirstRare M U b κ T z E with
  | none => rw [h] at spec; rw [spec] at he; exact False.elim (not_mem_empty _ he)
  | some f =>
    rw [h] at spec
    obtain ⟨fs,rare,_⟩ := mem_filter.mp spec.1
    have fa : f ∈ cappedActualAtoms M b := (mem_filter.mp (mem_filter.mp fs).1).1
    obtain ⟨fext,_⟩ := mem_filter.mp fs
    obtain ⟨_,fu⟩ := mem_filter.mp fext
    have fP := ((mem_cappedActualAtoms M b f).mp fa).1
    have ef := spec.2 e he
    have ea : e ∈ cappedActualAtoms M b := (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).1
    have outside : f.1 ∈ insert e.1 Q := by
      by_contra nf
      obtain ⟨fp,fpos,ff⟩ := (mem_cappedActualAtoms M b f).mp fa
      have dvd : f.1^f.2 ∣ b := ((mem_filter.mp fp).2.pow_dvd_iff_le_factorization bp.ne').mpr ff.ge
      rcases rare with fE|ff2
      · have mark : (f.1,1) ∈ cappedMarkerBankAtoms M U (cappedActualAtomValue e) E (insert e.1 Q) :=
          mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr
            ⟨mem_inter.mpr ⟨fE,(extE _ fE).1⟩,(extE _ fE).2,nf,
              (Nat.le_self_pow fpos.ne' f.1).trans ef⟩))
        exact avoid _ mark ((pow_dvd_pow _ (by omega : 1≤f.2)).trans dvd)
      · have mark : (f.1,2) ∈ cappedMarkerBankAtoms M U (cappedActualAtomValue e) E (insert e.1 Q) :=
          mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr
            ⟨fp,fu,nf,(Nat.pow_le_pow_right (by have := (mem_filter.mp fp).2.two_le; omega) (by omega : 2≤f.2)).trans ef⟩))
        exact avoid _ mark ((pow_dvd_pow _ (by omega : 2≤f.2)).trans dvd)
    have eq : f.1=e.1 := by
      rcases mem_insert.mp outside with eq|fq
      · exact eq
      · have reg := regular f.1 fq
        have first : f.2=1 := ((mem_cappedActualAtoms M b f).mp fa).2.2.symm.trans reg.2
        exact False.elim (rare.elim reg.1 (fun ne => ne first))
    apply congrArg some
    exact Prod.ext eq (((mem_cappedActualAtoms M b f).mp fa).2.2.symm.trans
      ((congrArg (fun p => b.factorization p) eq).trans ((mem_cappedActualAtoms M b e).mp ea).2.2))


theorem capped_marker_reciprocal_tail (U n : ℕ) (u : 0<U) :
    (∑ i ∈ range n, (1:ℝ)/((U+i+1:ℕ):ℝ)^2) ≤ 1/(U:ℝ)-1/((U+n:ℕ):ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have up : (0:ℝ)<(U+n:ℕ) := by exact_mod_cast (show 0<U+n by omega)
    have h : (1:ℝ)/((U+n+1:ℕ):ℝ)^2 ≤
        1/((U+n:ℕ):ℝ)-1/((U+n+1:ℕ):ℝ) := by
      let x : ℝ := ((U+n:ℕ):ℝ)
      have eq : ((U+n+1:ℕ):ℝ)=x+1 := by dsimp [x]; push_cast; ring
      rw [eq]
      change 1/(x+1)^2 ≤ 1/x-1/(x+1)
      have xp : 0<x := up
      have aux : 1/x-1/(x+1)=1/(x*(x+1)) := by field_simp [xp.ne',show x+1≠0 by positivity]
      rw [aux]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    simpa only [Nat.succ_eq_add_one] using (add_le_add ih h).trans_eq
      (show (1/(U:ℝ)-1/((U+n:ℕ):ℝ))+(1/((U+n:ℕ):ℝ)-1/((U+n+1:ℕ):ℝ)) =
        1/(U:ℝ)-1/((U+n+1:ℕ):ℝ) by ring)

theorem capped_marker_bank_mass (M U K : ℕ) (E D : Finset ℕ) (u : 0<U) :
    (∑ x ∈ cappedMarkerBankAtoms M U K E D, 1/((x.1^x.2:ℕ):ℝ)) ≤
      (∑ p ∈ E, 1/(p:ℝ))+1/(U:ℝ) := by
  classical
  let F := (E ∩ primesTo M).filter (fun p => U < p ∧ p ∉ D ∧ p ≤ K)
  let G := (primesTo M).filter (fun p => U < p ∧ p ∉ D ∧ p^2 ≤ K)
  let S := (range M).image (fun i => U+i+1)
  have gs : G⊆S := by
    intro p hp
    obtain ⟨hp,hu,_⟩ := mem_filter.mp hp
    have pm : p≤M := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)
    exact mem_image.mpr ⟨p-U-1,mem_range.mpr (by omega),by omega⟩
  have inj (i : ℕ) (hi : i ∈ range M) (j : ℕ) (hj : j ∈ range M)
      (h : U+i+1=U+j+1) : i=j := by omega
  have hg : (∑ p ∈ G, 1/(p:ℝ)^2) ≤ 1/(U:ℝ) := by
    refine (sum_le_sum_of_subset_of_nonneg gs (fun _ _ _ => by positivity)).trans ?_
    dsimp [S]
    rw [sum_image inj]
    exact (capped_marker_reciprocal_tail U M u).trans (sub_le_self _ (by positivity))
  have hf : (∑ p ∈ F, 1/(p:ℝ)) ≤ ∑ p ∈ E, 1/(p:ℝ) :=
    sum_le_sum_of_subset_of_nonneg
      (fun p hp => (mem_inter.mp (mem_filter.mp hp).1).1) (fun _ _ _ => by positivity)
  have dj : Disjoint (F.image (fun p => (p,1))) (G.image (fun p => (p,2))) := by
    rw [disjoint_left]
    intro x h1 h2
    obtain ⟨p,_,rfl⟩ := mem_image.mp h1
    obtain ⟨q,_,h⟩ := mem_image.mp h2
    exact (by have := congrArg Prod.snd h; omega)
  change (∑ x ∈ F.image (fun p => (p,1)) ∪ G.image (fun p => (p,2)), _) ≤ _
  rw [sum_union dj,
    sum_image (fun x _ y _ h => congrArg Prod.fst h),
    sum_image (fun x _ y _ h => congrArg Prod.fst h)]
  simpa only [pow_one,Nat.cast_pow] using add_le_add hf hg

theorem capped_first_rare_marker_bank_capacity (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      ∀ (s k : ℕ) (E Q : Finset ℕ) (e : ℕ×ℕ) (κ T : ℝ) (z : ℕ→ℝ),
      0<k → k≤M →
      let H := (M:ℝ)/k
      let U := cappedAdaptiveU M A
      let Pu := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
      let C := exp (1+log 4/log 2-log (log 2)+2/log 2)
      0<U → H ≥ cappedAdaptivePZero M A → (cappedActualAtomValue e:ℝ) ≤ H →
      k.primeFactors ⊆ insert e.1 Q →
      (∑ p ∈ E, 1/(p:ℝ))+1/(U:ℝ) ≤ ε/(144*C) →
      (∀ p ∈ E, p ∈ primesTo M ∧ U<p) →
      (∀ b ∈ cappedActualExactBank s M k U, 0<b ∧
        e ∈ cappedAssemblySmallRareAtoms M U b κ T z E ∧
        ∀ q ∈ Q, q ∉ E ∧ b.factorization q=1) →
      (1-ε)*(H*Pu) ≤ (((cappedActualExactBank s M k U).filter
        (fun b => cappedAssemblyFirstRare M U b κ T z E=some e)).card:ℝ) := by
  filter_upwards [capped_actual_adaptive_forbidden_bank_relative ε ep] with M bank
  intro A range lower s k E Q e κ T z kp km H U Pu C Up HH Hcut fac fee Eext ex
  let markers := cappedMarkerBankAtoms M U (cappedActualAtomValue e) E (insert e.1 Q)
  have size := capped_marker_bank_mass M U (cappedActualAtomValue e) E (insert e.1 Q) Up
  have data := capped_marker_bank_data M U (cappedActualAtomValue e) k E (insert e.1 Q) kp fac Hcut
  have cap := (bank A range lower s k markers kp km HH data (size.trans fee)).1
  refine cap.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro b hb
  obtain ⟨hb,ban⟩ := mem_filter.mp hb
  obtain ⟨bp,he,reg⟩ := ex b hb
  exact mem_filter.mpr ⟨hb,capped_marker_bank_forces_first M U b κ T z E Q e bp Eext he reg ban⟩


theorem capped_marker_bank_forces_none (M U b K : ℕ) (κ T : ℝ) (z : ℕ → ℝ)
    (E Q : Finset ℕ) (bp : 0<b) (cut : T ≤ (K:ℝ))
    (extE : ∀ p ∈ E, p ∈ primesTo M ∧ U<p)
    (regular : ∀ q ∈ Q, q ∉ E ∧ b.factorization q=1)
    (avoid : ∀ u ∈ cappedMarkerBankAtoms M U K E Q, ¬u.1^u.2 ∣ b) :
    cappedAssemblyFirstRare M U b κ T z E = none := by
  classical
  have spec := capped_actual_first_rare_spec M U b κ T z E
  cases h : cappedAssemblyFirstRare M U b κ T z E with
  | none => rfl
  | some f =>
    rw [h] at spec
    obtain ⟨fs,rare,small⟩ := mem_filter.mp spec.1
    obtain ⟨fext,_⟩ := mem_filter.mp fs
    obtain ⟨fa,fu⟩ := mem_filter.mp fext
    obtain ⟨fp,fpos,ff⟩ := (mem_cappedActualAtoms M b f).mp fa
    have low : cappedActualAtomValue f ≤ K := Nat.cast_le.mp (small.trans cut)
    have dvd : f.1^f.2 ∣ b := ((mem_filter.mp fp).2.pow_dvd_iff_le_factorization bp.ne').mpr ff.ge
    exfalso
    by_cases fq : f.1 ∈ Q
    · have reg := regular f.1 fq
      exact rare.elim reg.1 (fun ne => ne (ff.symm.trans reg.2))
    · rcases rare with fE|ff2
      · have mark : (f.1,1) ∈ cappedMarkerBankAtoms M U K E Q :=
          mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr
            ⟨mem_inter.mpr ⟨fE,(extE _ fE).1⟩,(extE _ fE).2,fq,
              (Nat.le_self_pow fpos.ne' f.1).trans low⟩))
        exact avoid _ mark ((pow_dvd_pow _ (by omega : 1≤f.2)).trans dvd)
      · have mark : (f.1,2) ∈ cappedMarkerBankAtoms M U K E Q :=
          mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr
            ⟨fp,fu,fq,(Nat.pow_le_pow_right (mem_filter.mp fp).2.pos (by omega : 2≤f.2)).trans low⟩))
        exact avoid _ mark ((pow_dvd_pow _ (by omega : 2≤f.2)).trans dvd)

theorem capped_none_marker_bank_capacity (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      ∀ (s k K : ℕ) (E Q : Finset ℕ) (κ T : ℝ) (z : ℕ→ℝ),
      0<k → k≤M →
      let H := (M:ℝ)/k
      let U := cappedAdaptiveU M A
      let Pu := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
      let C := exp (1+log 4/log 2-log (log 2)+2/log 2)
      0<U → H ≥ cappedAdaptivePZero M A → T ≤ (K:ℝ) → (K:ℝ) ≤ H →
      k.primeFactors ⊆ Q →
      (∑ p ∈ E, 1/(p:ℝ))+1/(U:ℝ) ≤ ε/(144*C) →
      (∀ p ∈ E, p ∈ primesTo M ∧ U<p) →
      (∀ b ∈ cappedActualExactBank s M k U, 0<b ∧
        ∀ q ∈ Q, q ∉ E ∧ b.factorization q=1) →
      (1-ε)*(H*Pu) ≤ (((cappedActualExactBank s M k U).filter
        (fun b => cappedAssemblyFirstRare M U b κ T z E=none)).card:ℝ) := by
  filter_upwards [capped_actual_adaptive_forbidden_bank_relative ε ep] with M bank
  intro A range lower s k K E Q κ T z kp km H U Pu C Up HH cut Hcut fac fee Eext ex
  let markers := cappedMarkerBankAtoms M U K E Q
  have size := capped_marker_bank_mass M U K E Q Up
  have data := capped_marker_bank_data M U K k E Q kp fac Hcut
  have cap := (bank A range lower s k markers kp km HH data (size.trans fee)).1
  refine cap.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro b hb
  obtain ⟨hb,ban⟩ := mem_filter.mp hb
  obtain ⟨bp,reg⟩ := ex b hb
  exact mem_filter.mpr ⟨hb,capped_marker_bank_forces_none M U b K κ T z E Q bp cut Eext reg ban⟩

end
end Erdos708

