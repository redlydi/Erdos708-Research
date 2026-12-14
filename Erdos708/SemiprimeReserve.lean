import Erdos708.FourPrimeExpansion

namespace Erdos708
open Finset

/-- REPORT §1. For every fixed expansion factor and reserve size the
same threshold works for every shift, family and choice of deleted points. -/
theorem semiprime_reserved_expansion (K h : ℕ) :
    ∃ N : ℕ, ∀ (L s : ℕ) (T : Finset (ℕ×ℕ)) (F : Finset ℕ),
      N ≤ L → F.card ≤ h → T.Nonempty →
      (∀ i ∈ T, i.1.Prime ∧ i.2.Prime) →
      (∀ i ∈ T, i.1 ≤ i.2) → (∀ i ∈ T, i.1*i.2 ≤ L) →
      let V := T.biUnion (fun i => (window s L).filter (i.1 ∣ ·))
      L.sqrt ≤ V.card ∧ K*T.card ≤ (V \ F).card := by
  obtain ⟨c,cp,N,rate⟩ := semiprime_uniform_rate
  let B := 2*((K+h:ℕ):ℝ)/c
  obtain ⟨n,hn⟩ := exists_nat_ge (Real.exp (2+B^2))
  refine ⟨max N n,?_⟩
  intro L s T F big hf ne prime ordered bound V
  constructor
  · obtain ⟨i,hi⟩ := ne
    have ip : i.1 ≤ L.sqrt := Nat.le_sqrt.mpr
      ((Nat.mul_le_mul_left _ (ordered i hi)).trans (bound i hi))
    have cap := interval_multiple_capacity s L i.1 L.sqrt (prime i hi).1.pos
      ((Nat.mul_le_mul_left _ ip).trans (Nat.sqrt_le L))
    refine cap.trans (card_le_card ?_)
    intro b hb
    exact mem_biUnion.mpr ⟨i,hi,hb⟩
  have nl : n ≤ L := (le_max_right _ _).trans big
  have ll : 2+B^2 ≤ Real.log L := by
    have a := Real.log_le_log (Real.exp_pos _) (hn.trans (show (n:ℝ) ≤ L by exact_mod_cast nl))
    rwa [Real.log_exp] at a
  have lp : 1 < Real.log L := by linarith [sq_nonneg B]
  have logpos := Real.log_pos lp
  have ln := (lt_trans zero_lt_one lp).le
  let y := Real.sqrt (Real.log L)
  have by' : B ≤ y := Real.le_sqrt_of_sq_le (by linarith only [ll])
  have cy : 2*((K+h:ℕ):ℝ) ≤ y*c := (div_le_iff₀ cp).mp by'
  have logbound : Real.log (Real.log L) ≤ 2*y := by
    have hy := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (lt_trans zero_lt_one lp))
    rw [Real.log_sqrt ln] at hy
    dsimp [y]
    linarith only [hy]
  have mult : ((K+h:ℕ):ℝ) ≤ c*Real.log L / Real.log (Real.log L) := by
    apply (le_div_iff₀ logpos).mpr
    calc
      _ ≤ ((K+h:ℕ):ℝ)*(2*y) := mul_le_mul_of_nonneg_left logbound (Nat.cast_nonneg _)
      _ = 2*((K+h:ℕ):ℝ)*y := by ring
      _ ≤ y*c*y := mul_le_mul_of_nonneg_right cy (Real.sqrt_nonneg _)
      _ = c*Real.log L := by rw [mul_comm y c,mul_assoc,← sq,show y^2 = Real.log L from Real.sq_sqrt ln]
  have full : (K+h)*T.card ≤ V.card := by
    have a := (mul_le_mul_of_nonneg_right mult (Nat.cast_nonneg T.card)).trans
      (rate L s T ((le_max_left _ _).trans big) prime ordered bound)
    exact_mod_cast a
  have sub : V ⊆ (V \ F) ∪ F := by
    intro b hb
    by_cases bf : b ∈ F
    · exact mem_union_right _ bf
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hb,bf⟩)
  have up := full.trans ((card_le_card sub).trans (card_union_le _ _))
  have low := Nat.le_mul_of_pos_right h (card_pos.mpr ne)
  rw [add_mul] at up
  omega

end Erdos708
