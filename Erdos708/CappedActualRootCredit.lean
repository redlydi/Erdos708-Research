import Erdos708.CappedActualRootGeometry
import Erdos708.SlowActualReserve
namespace Erdos708
open Finset
noncomputable section

/-- An exact atom bank has the declared small profile and its declared full
root exponent, with no restriction on the other target exponents. -/
theorem capped_actual_exact_bank_profile_root (D : Finset (ℕ × ℕ)) (q : ℕ × ℕ)
    (s M h U b : ℕ) (hp : 0 < h)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ h → p ≤ U)
    (pr : ∀ a ∈ D, a.1.Prime ∧ U < a.1) (qm : q ∈ D) (qpos : 0 < q.2)
    (di : Set.InjOn Prod.fst (↑D : Set (ℕ × ℕ)))
    (hb : b ∈ cappedActualExactBank s M (h*D.prod cappedActualAtomValue) U) :
    slowActualProfile U b = h ∧ b.factorization q.1 = q.2 := by
  let d := D.prod cappedActualAtomValue
  have dpr (a : ℕ × ℕ) (ad : a ∈ D) := (pr a ad).1
  have dp : 0 < d := prod_pos (fun a ha => pow_pos (dpr a ha).pos _)
  have kp := Nat.mul_pos hp dp
  obtain ⟨bw,kb,vals⟩ := (capped_actual_exact_bank_mem_factorization s M (h*d) U b kp).mp hb
  have bp : 0 < b := by have := (mem_Ioc.mp bw).1; omega
  have hd : h ∣ b := (dvd_mul_right h d).trans kb
  have qdiv : q.1 ∣ h*d := dvd_mul_of_dvd_right
    ((dvd_pow_self _ qpos.ne').trans (dvd_prod_of_mem cappedActualAtomValue qm)) _
  have qh : h.factorization q.1 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro qh
    exact (not_le_of_gt (pr q qm).2) (smooth _ (dpr q qm) qh)
  constructor
  · have hs (p : ℕ) (pp : p.Prime) (pd : p ∣ h) : p ∈ primesTo U :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (smooth p pp pd)),pp⟩
    have clean (p : ℕ) (pm : p ∈ primesTo U) : ¬p ∣ b/h := by
      have pn : (b/h) ≠ 0 := (Nat.div_pos (Nat.le_of_dvd bp hd) hp).ne'
      have pp := (mem_filter.mp pm).2
      have le := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp pm).1)
      have dz : d.factorization p = 0 := capped_actual_atom_product_valuation_absent D p dpr
        (fun a ha eq => by have h := (pr a ha).2; omega)
      have val := vals p pp (Or.inr pm)
      rw [Nat.factorization_mul hp.ne' dp.ne',Finsupp.add_apply,dz,add_zero] at val
      rw [pp.dvd_iff_one_le_factorization pn,Nat.factorization_div hd,Finsupp.tsub_apply,val]
      omega
    exact (slow_exact_profile_partition U b bp).unique (slowActualProfile_spec U b bp)
      ⟨hp,hd,hs,clean⟩
  · rw [vals q.1 (dpr q qm) (Or.inl qdiv),Nat.factorization_mul hp.ne' dp.ne',
      Finsupp.add_apply,qh,zero_add]
    exact capped_actual_atom_product_valuation D q dpr di qm

/-- §6 (14): aggregate every credited root against the one actual hinge
budget. A row is charged only for distinct exact full atoms of its own
small profile. -/
theorem capped_actual_exact_root_credit_budget (M U : ℕ) (I : Finset ℕ)
    (J : Finset (ℕ × (ℕ × ℕ))) (B : ℕ × (ℕ × ℕ) → Finset ℕ) (z : ℕ → ℝ)
    (σ θ : ℝ) (sp : 0 < σ) (_tp : 0 < θ)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p)
    (subset : ∀ k ∈ J, B k ⊆ I)
    (exactRoots : ∀ k ∈ J, ∀ b ∈ B k, slowActualProfile U b = k.1 ∧
      k.2.1 ∈ primesTo M ∧ 0 < k.2.2 ∧ b.factorization k.2.1 = k.2.2)
    (rootPrice : ∀ k ∈ J, θ ≤ cappedActualAtomPrice z k.2)
    (overload : ∀ k ∈ J, ∀ b ∈ B k, 1+σ ≤ cappedActualLoad M z b) :
    θ*(∑ k ∈ J, ((B k).card:ℝ)) ≤
      ((1+σ)/σ)*(∑ b ∈ I, max (cappedActualLoad M z b-1) 0) := by
  classical
  have point (b : ℕ) :
      (∑ k ∈ J, if b ∈ B k then θ else (0:ℝ)) ≤
        ((1+σ)/σ)*max (cappedActualLoad M z b-1) 0 := by
    let K := J.filter (fun k => b ∈ B k)
    rw [← sum_filter]
    by_cases hK : K.Nonempty
    · obtain ⟨k,km⟩ := hK
      obtain ⟨kj,kx⟩ := mem_filter.mp km
      let S := K.image Prod.snd
      have inj : Set.InjOn Prod.snd (↑K : Set (ℕ × (ℕ × ℕ))) := by
        intro a ah c ch ac
        obtain ⟨aj,ax⟩ := mem_filter.mp ah
        obtain ⟨cj,cx⟩ := mem_filter.mp ch
        exact Prod.ext ((exactRoots a aj b ax).1.symm.trans (exactRoots c cj b cx).1) ac
      have wt : (∑ k ∈ K, θ) ≤ ∑ u ∈ S, cappedActualAtomPrice z u := by
        rw [sum_image (fun _ ha _ hc eq => inj ha hc eq)]
        exact sum_le_sum (fun a ha => rootPrice a (mem_filter.mp ha).1)
      have ex : ∀ u ∈ S, u.1 ∈ primesTo M ∧ 0 < u.2 ∧ b.factorization u.1 = u.2 := by
        intro u hu
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
        exact (exactRoots a (mem_filter.mp ha).1 b (mem_filter.mp ha).2).2
      have over := overload k kj b kx
      have hinge : cappedActualLoad M z b ≤ ((1+σ)/σ)*
          max (cappedActualLoad M z b-1) 0 := by
        have pos : 0 ≤ cappedActualLoad M z b-1 := by linarith
        rw [max_eq_left pos,div_mul_eq_mul_div]
        apply (le_div_iff₀ sp).mpr
        linarith only [over]
      exact wt.trans ((capped_actual_exact_root_load M b z S price ex).2.trans hinge)
    · change (∑ k ∈ K, θ) ≤ _
      rw [not_nonempty_iff_eq_empty.mp hK,sum_empty]
      exact mul_nonneg (by positivity) (le_max_right _ _)
  have changeSum : θ*(∑ k ∈ J, ((B k).card:ℝ)) =
      ∑ b ∈ I, ∑ k ∈ J, if b ∈ B k then θ else (0:ℝ) := by
    rw [mul_sum,sum_comm]
    apply sum_congr rfl
    intro k hk
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (subset k hk),sum_const,nsmul_eq_mul]
    ring
  rw [changeSum,mul_sum]
  exact sum_le_sum (fun b _ => point b)

/-- Actual loads increase under divisibility, including for large target atoms. -/
theorem capped_actual_load_mono_dvd (M : ℕ) (z : ℕ → ℝ)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p) {a b : ℕ}
    (ap : 0 < a) (bp : 0 < b) (d : a ∣ b) :
    cappedActualLoad M z a ≤ cappedActualLoad M z b := by
  apply sum_le_sum
  intro p pp
  have fac := (Nat.factorization_le_iff_dvd ap.ne' bp.ne').mpr d p
  apply min_le_min_right
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr fac) (price p pp)

/-- Scalar cancellation of the finite second moment. -/
theorem capped_actual_cancel_root_second_moment (c S n K : ℝ)
    (cp : 0 < c) (Sn : 0 ≤ S) (nn : 0 ≤ n) (Kn : 0 ≤ K)
    (bound : (c*S)^2 ≤ n*(K*S)) : S ≤ (K/c^2)*n := by
  by_cases h : S = 0
  · rw [h] at bound ⊢
    positivity
  · have Sp := lt_of_le_of_ne Sn (Ne.symm h)
    have h' : (c^2*S)*S ≤ (K*n)*S := by convert bound using 1 <;> ring
    have le := le_of_mul_le_mul_right h' Sp
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using le)

/-- Eq. (14) with explicit constants. The actual bank comparison supplies
the single-bank lower count; the source multiplicity calculation supplies
the demand bound. All target-side credits are summed here exactly once by
the unique small profile and each exact external prime power. -/
theorem capped_actual_common_root_credit_transfer (M U s R : ℕ) (T : Finset ℕ)
    (J : Finset (ℕ × (ℕ × ℕ))) (P : Finset (ℕ × ℕ))
    (F : ℕ × (ℕ × ℕ) → Finset (Finset (ℕ × ℕ))) (N : ℕ × (ℕ × ℕ) → ℕ)
    (z : ℕ → ℝ) (σ θ c b₀ : ℝ) (hu : 2 ≤ U)
    (sp : 0 < σ) (tp : 0 < θ) (cp : 0 < c) (bn : 0 ≤ b₀)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p)
    (pr : ∀ a ∈ P, a.1 ∈ primesTo M ∧ U < a.1 ∧ 0 < a.2)
    (base : ∀ k ∈ J, 0 < k.1 ∧ k.1*U*N k ≤ M ∧ k.2 ∈ P ∧
      (∀ p : ℕ, p.Prime → p ∣ k.1 → p ≤ U) ∧ θ ≤ cappedActualAtomPrice z k.2 ∧
      cappedActualLoad M z k.1 < 1)
    (fam : ∀ k ∈ J, ∀ D ∈ F k, D ⊆ P ∧ D.card ≤ R ∧ k.2 ∈ D ∧
      (D.prod cappedActualAtomValue)^2 ≤ N k*cappedActualAtomValue k.2 ∧
      Set.InjOn Prod.fst (↑D : Set (ℕ × ℕ)) ∧
      1+σ ≤ cappedActualLoad M z (k.1*D.prod cappedActualAtomValue)) :
    let V := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
    let H := fun k : ℕ × (ℕ × ℕ) => (M:ℝ)/k.1*V
    let C := 72*Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
    let S := fun k => H k*∑ D ∈ F k, (1:ℝ)/(D.prod cappedActualAtomValue : ℕ)
    (∀ k ∈ J, ∀ D ∈ F k, c*(H k/(D.prod cappedActualAtomValue:ℕ)) ≤
      ((cappedActualExactBank s M (k.1*D.prod cappedActualAtomValue) U).card:ℝ)) →
    (T.card:ℝ) ≤ b₀*(∑ k ∈ J, S k) →
    (T.card:ℝ) ≤
      (b₀*(C*(2:ℝ)^R*Real.exp (∑ p ∈ P, (1:ℝ)/cappedActualAtomValue p)/c^2)*((1+σ)/σ)/θ)*
      (∑ b ∈ (window s M).filter (fun b => cappedActualLoad M z (slowActualProfile U b) < 1),
          max (cappedActualLoad M z b-1) 0) := by
  classical
  intro V H C S low demand
  let μ := ∑ p ∈ P, (1:ℝ)/cappedActualAtomValue p
  let K := C*(2:ℝ)^R*Real.exp μ
  let B := fun k : ℕ × (ℕ × ℕ) => (F k).biUnion fun D =>
    cappedActualExactBank s M (k.1*D.prod cappedActualAtomValue) U
  let I := (window s M).filter (fun b => cappedActualLoad M z (slowActualProfile U b) < 1)
  have Vn : 0 ≤ V := by
    apply prod_nonneg
    intro p pp
    have pr := (mem_filter.mp pp).2
    exact sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast pr.one_lt.le) (by positivity))
  have Kn : 0 ≤ K := by unfold K C; positivity
  have P' (a : ℕ × ℕ) (ap : a ∈ P) : a.1.Prime ∧ U < a.1 ∧ 0 < a.2 :=
    ⟨(mem_filter.mp (pr a ap).1).2,(pr a ap).2⟩
  have labels k hk D hd : D ⊆ P ∧ D.card ≤ R ∧ k.2 ∈ D ∧
      (D.prod cappedActualAtomValue)^2 ≤ N k*cappedActualAtomValue k.2 ∧
      Set.InjOn Prod.fst (↑D : Set (ℕ × ℕ)) :=
    ⟨(fam k hk D hd).1,(fam k hk D hd).2.1,(fam k hk D hd).2.2.1,
      (fam k hk D hd).2.2.2.1,(fam k hk D hd).2.2.2.2.1⟩
  have exactB (k : ℕ × (ℕ × ℕ)) (hk : k ∈ J) (b : ℕ) (hb : b ∈ B k) : slowActualProfile U b = k.1 ∧
      k.2.1 ∈ primesTo M ∧ 0 < k.2.2 ∧ b.factorization k.2.1 = k.2.2 := by
    obtain ⟨D,hd,bd⟩ := mem_biUnion.mp hb
    have q := pr k.2 (base k hk).2.2.1
    have e := capped_actual_exact_bank_profile_root D k.2 s M k.1 U b
      (base k hk).1 (base k hk).2.2.2.1
      (fun a ha => (P' a ((fam k hk D hd).1 ha)).1 |> fun pp =>
        ⟨pp,(P' a ((fam k hk D hd).1 ha)).2.1⟩)
      (fam k hk D hd).2.2.1 q.2.2 (fam k hk D hd).2.2.2.2.1 bd
    exact ⟨e.1,q.1,q.2.2,e.2⟩
  have BI : ∀ k ∈ J, B k ⊆ I := by
    intro k hk b hb
    have eq := (exactB k hk b hb).1
    obtain ⟨D,hd,bd⟩ := mem_biUnion.mp hb
    exact mem_filter.mpr ⟨(mem_filter.mp bd).1,by
      rw [eq]
      exact (base k hk).2.2.2.2.2⟩
  have overloaded (k : ℕ × (ℕ × ℕ)) (hk : k ∈ J) (b : ℕ) (hb : b ∈ B k) : 1+σ ≤ cappedActualLoad M z b := by
    obtain ⟨D,hd,bd⟩ := mem_biUnion.mp hb
    have bw := (mem_filter.mp bd).1
    have bp : 0 < b := by have := (mem_Ioc.mp bw).1; omega
    have dp : 0 < D.prod cappedActualAtomValue :=
      prod_pos (fun a ha => pow_pos (P' a ((fam k hk D hd).1 ha)).1.pos _)
    exact (fam k hk D hd).2.2.2.2.2.trans
      (capped_actual_load_mono_dvd M z price (Nat.mul_pos (base k hk).1 dp) bp (mem_filter.mp bd).2.1)
  have credit := capped_actual_exact_root_credit_budget M U I J B z σ θ sp tp price BI
    exactB (fun k hk => (base k hk).2.2.2.2.1) overloaded
  have count (k : ℕ × (ℕ × ℕ)) (hk : k ∈ J) : S k ≤ (K/c^2)*((B k).card:ℝ) := by
    have sec := capped_actual_common_root_union P (F k) k.2 s M k.1 U (N k) R c
      (base k hk).1 hu (base k hk).2.1 cp.le (base k hk).2.2.2.1 P'
      (base k hk).2.2.1 (labels k hk) (low k hk)
    have Sn : 0 ≤ S k := mul_nonneg (mul_nonneg (by positivity) Vn)
      (sum_nonneg (fun _ _ => by positivity))
    exact capped_actual_cancel_root_second_moment c (S k) _ K cp Sn
      (Nat.cast_nonneg _) Kn sec
  have sc := sum_le_sum count
  rw [← mul_sum] at sc
  let A := ∑ b ∈ I, max (cappedActualLoad M z b-1) 0
  have bound : (∑ k ∈ J, ((B k).card:ℝ)) ≤ (((1+σ)/σ)/θ)*A := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ tp).mpr (by simpa only [mul_comm] using credit)
  have zero : 0 ≤ K/c^2 := by positivity
  calc
    _ ≤ b₀ * ((K/c^2) * ∑ k ∈ J, ((B k).card:ℝ)) :=
      demand.trans (mul_le_mul_of_nonneg_left sc bn)
    _ ≤ b₀ * ((K/c^2) * ((((1+σ)/σ)/θ)*A)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound zero) bn
    _ = _ := by unfold K A; ring

/-- From per-label source multiplicities to the demand used in (14). -/
theorem capped_actual_root_assignment_demand
    (T : Finset ℕ) (J : Finset (ℕ × (ℕ × ℕ)))
    (F : ℕ × (ℕ × ℕ) → Finset (Finset (ℕ × ℕ)))
    (key : ℕ → ℕ × (ℕ × ℕ)) (label : ℕ → Finset (ℕ × ℕ))
    (H : (ℕ × (ℕ × ℕ)) → ℝ) (b₀ : ℝ)
    (assigned : ∀ a ∈ T, key a ∈ J ∧ label a ∈ F (key a))
    (demand : ∀ k ∈ J, ∀ D ∈ F k,
      (((T.filter (fun a => key a = k ∧ label a = D)).card):ℝ) ≤
        b₀*(H k/(D.prod cappedActualAtomValue:ℕ))) :
    (T.card:ℝ) ≤ b₀ * ∑ k ∈ J, H k*∑ D ∈ F k, (1:ℝ)/(D.prod cappedActualAtomValue:ℕ) := by
  classical
  have partition (a : ℕ) (ha : a ∈ T) :
      ∑ k ∈ J, ∑ D ∈ F k, (if key a = k ∧ label a = D then (1:ℝ) else 0) = 1 := by
    obtain ⟨jk,fk⟩ := assigned a ha
    rw [sum_eq_single (key a)]
    · simp [fk]
    · intro k hk ne
      simp only [show key a ≠ k from Ne.symm ne,false_and,if_false,sum_const_zero]
    · exact fun h => (h jk).elim
  have counts :
      (∑ k ∈ J, ∑ D ∈ F k, (((T.filter (fun a => key a = k ∧ label a = D)).card):ℝ)) =
        T.card := by
    simp_rw [← sum_boole]
    simp_rw [sum_comm (t := T)]
    calc
      _ = ∑ a ∈ T, (1:ℝ) := sum_congr rfl partition
      _ = _ := by simp
  rw [← counts,mul_sum]
  apply sum_le_sum
  intro k hk
  rw [mul_sum]
  refine (sum_le_sum (demand k hk)).trans_eq ?_
  rw [mul_sum]
  apply sum_congr rfl
  intro D hD
  ring

end
end Erdos708

