import Erdos708.AnalyticFiniteInputs
import Erdos708.PrimePowerBand
import Erdos708.Interpolation

namespace Erdos708
open Finset Filter Real
open scoped Topology
noncomputable section

/-!
Source: `reports/05-global/erdos708-stage4-joint-threshold-duality.md`,
§3, lines 47–55. The logarithmic budget is `t = log X`; thus `X = exp t`.
The lower endpoint is included, exactly as in Theorem 1. These are the
arithmetic inputs to the subsequence argument, not a proof of that theorem.
-/

/-- The full prime band, including primes exactly at either endpoint. -/
def jointActualPrimeBand (a b t : ℝ) : Finset ℕ :=
  (primesTo ⌊exp (b*t)⌋₊).filter (fun p => exp (a*t) ≤ (p:ℝ))

theorem joint_actual_prime_band_mem (a b t : ℝ) (p : ℕ) :
    p ∈ jointActualPrimeBand a b t ↔
      p.Prime ∧ exp (a*t) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp (b*t) := by
  constructor
  · intro hp
    obtain ⟨hu,hl⟩ := mem_filter.mp hp
    obtain ⟨hr,pp⟩ := mem_filter.mp hu
    have hn : p ≤ ⌊exp (b*t)⌋₊ := Nat.le_of_lt_succ (mem_range.mp hr)
    exact ⟨pp,hl,(Nat.le_floor_iff (exp_pos _).le).mp hn⟩
  · rintro ⟨pp,hl,hu⟩
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hu)),pp⟩,hl⟩

private theorem joint_actual_open_band_sub (a b t : ℝ) :
    primesTo ⌊exp (b*t)⌋₊ \ primesTo ⌊exp (a*t)⌋₊ ⊆
      jointActualPrimeBand a b t := by
  intro p hp
  obtain ⟨hu,hl⟩ := mem_sdiff.mp hp
  have pp := (mem_filter.mp hu).2
  have hn : ⌊exp (a*t)⌋₊ < p := by
    by_contra! h
    exact hl (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h),pp⟩)
  have lower : exp (a*t) < (p:ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_of_lt hn)
  exact mem_filter.mpr ⟨hu,lower.le⟩

/-- Adding the closed lower endpoint costs at most its one possible atom.
This keeps the source's endpoint convention in the Mertens application. -/
theorem joint_actual_prime_band_endpoint (a b t : ℝ) :
    let Q := primesTo ⌊exp (b*t)⌋₊ \ primesTo ⌊exp (a*t)⌋₊
    0 ≤ (∑ p ∈ jointActualPrimeBand a b t, 1/(p:ℝ)) -
      (∑ p ∈ Q, 1/(p:ℝ)) ∧
    (∑ p ∈ jointActualPrimeBand a b t, 1/(p:ℝ)) -
      (∑ p ∈ Q, 1/(p:ℝ)) ≤ exp ((-a)*t) := by
  classical
  intro Q
  let E := jointActualPrimeBand a b t \ Q
  have sub : Q ⊆ jointActualPrimeBand a b t := joint_actual_open_band_sub a b t
  have eq : (∑ p ∈ jointActualPrimeBand a b t, 1/(p:ℝ)) -
      (∑ p ∈ Q, 1/(p:ℝ)) = ∑ p ∈ E, 1/(p:ℝ) := by
    have h := sum_sdiff (f := fun p : ℕ => (1:ℝ)/p) sub
    dsimp [E]
    linarith only [h]
  have boundary (p : ℕ) (hp : p ∈ E) : (p:ℝ) = exp (a*t) := by
    obtain ⟨hb,hq⟩ := mem_sdiff.mp hp
    obtain ⟨pp,hl,_⟩ := (joint_actual_prime_band_mem a b t p).mp hb
    have hu : p ≤ ⌊exp (a*t)⌋₊ := by
      by_contra! h
      exact hq (mem_sdiff.mpr ⟨(mem_filter.mp hb).1,fun hm => by
        have le := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hm).1)
        omega⟩)
    exact le_antisymm ((Nat.le_floor_iff (exp_pos _).le).mp hu) hl
  have card : E.card ≤ 1 := card_le_one.mpr fun p hp q hq => by
    exact_mod_cast (boundary p hp).trans (boundary q hq).symm
  have atom (p : ℕ) (hp : p ∈ E) : 1/(p:ℝ) ≤ exp ((-a)*t) := by
    rw [boundary p hp,neg_mul,exp_neg,one_div]
  rw [eq]
  constructor
  · exact sum_nonneg fun _ _ => by positivity
  · calc
      _ ≤ ∑ _p ∈ E, exp ((-a)*t) := sum_le_sum atom
      _ = (E.card:ℝ)*exp ((-a)*t) := by simp [nsmul_eq_mul]
      _ ≤ 1*exp ((-a)*t) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast card) (exp_pos _).le
      _ = _ := one_mul _

/-- The actual closed bands give every interval mass of the unmarked
projection `dx/x`, by the already checked Mertens power-band estimate. -/
theorem joint_actual_prime_band_mass_limit (a b : ℝ) (ap : 0 < a) (ab : a ≤ b) :
    Tendsto (fun t : ℝ => ∑ p ∈ jointActualPrimeBand a b t, 1/(p:ℝ))
      atTop (𝓝 (log (b/a))) := by
  have small : Tendsto (fun t : ℝ => exp ((-a)*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (by linarith : -a < 0)).mpr tendsto_id)
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨T,hT⟩ := prime_power_band_mass_limit a b ap ab (ε/2) (by linarith)
  filter_upwards [eventually_ge_atTop T,
    small.eventually (eventually_lt_nhds (by linarith : (0:ℝ) < ε/2))] with t ht hs
  obtain ⟨lo,hi⟩ := joint_actual_prime_band_endpoint a b t
  dsimp only at lo hi
  have h := abs_lt.mp (hT t ht)
  rw [Real.dist_eq]
  apply abs_lt.mpr
  constructor <;> linarith only [lo,hi,h.1,h.2,hs]

/-- All active subfamilies in the source's band have the same eventual
reciprocal-mass bound; prices and the chosen subfamily are quantified last. -/
theorem joint_actual_eventual_mass_bound (c : ℝ) (cp : 0 < c) (cu : c < 1) :
    ∀ᶠ t : ℝ in atTop, ∀ P ⊆ jointActualPrimeBand c 1 t,
      (∑ p ∈ P, 1/(p:ℝ)) ≤ log (1/c)+1 := by
  have h := (joint_actual_prime_band_mass_limit c 1 cp cu.le).eventually
    (eventually_le_nhds (by linarith : log (1/c) < log (1/c)+1))
  filter_upwards [h] with t ht
  intro P sub
  exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans ht

theorem joint_actual_reciprocal_cutoff (c t : ℝ) (P : Finset ℕ)
    (sub : P ⊆ jointActualPrimeBand c 1 t) (p : ℕ) (hp : p ∈ P) :
    1/(p:ℝ) ≤ exp ((-c)*t) := by
  have lower := ((joint_actual_prime_band_mem c 1 t p).mp (sub hp)).2.1
  have h := one_div_le_one_div_of_le (exp_pos _) lower
  simpa [neg_mul,exp_neg,one_div] using h

/-- The repeated-prime error tends to zero on every actual sequence of
arithmetic instances. No reciprocal-mass or small-atom hypothesis is added. -/
theorem joint_actual_reciprocal_square_limit (c : ℝ) (cp : 0 < c) (cu : c < 1)
    (t : ℕ → ℝ) (grow : Tendsto t atTop atTop) (P : ℕ → Finset ℕ)
    (sub : ∀ n, P n ⊆ jointActualPrimeBand c 1 (t n)) :
    Tendsto (fun n => ∑ p ∈ P n, (1/(p:ℝ))^2) atTop (𝓝 0) := by
  let K := log (1/c)+1
  have small : Tendsto (fun n => exp ((-c)*t n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (by linarith : -c < 0)).mpr grow)
  have major : Tendsto (fun n => exp ((-c)*t n)*K) atTop (𝓝 0) := by
    simpa using small.mul_const K
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds major
  · exact Eventually.of_forall fun n => sum_nonneg fun _ _ => sq_nonneg _
  · filter_upwards [grow.eventually (joint_actual_eventual_mass_bound c cp cu)] with n hn
    calc
      _ ≤ ∑ p ∈ P n, exp ((-c)*t n)*(1/(p:ℝ)) := by
        apply sum_le_sum
        intro p hp
        rw [sq]
        exact mul_le_mul_of_nonneg_right
          (joint_actual_reciprocal_cutoff c (t n) (P n) (sub n) p hp) (by positivity)
      _ = exp ((-c)*t n)*(∑ p ∈ P n, 1/(p:ℝ)) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hn (P n) (sub n)) (exp_pos _).le

/-- Apply the checked product-Laplace estimate to actual prime bands.
Only convergence of the marked intensity integrals remains an input;
the reciprocal-mass and vanishing-atom conditions are proved arithmetically. -/
theorem joint_actual_independent_laplace_limit (c : ℝ) (cp : 0 < c) (cu : c < 1)
    (t : ℕ → ℝ) (grow : Tendsto t atTop atTop) (P : ℕ → Finset ℕ)
    (sub : ∀ n, P n ⊆ jointActualPrimeBand c 1 (t n))
    (w : ℕ → ℕ → ℝ) (wp : ∀ n, ∀ p ∈ P n, 0 ≤ w n p)
    (s L : ℝ) (sp : 0 ≤ s)
    (intensity : Tendsto (fun n => ∑ p ∈ P n,
      (1/(p:ℝ))*(exp (-s*w n p)-1)) atTop (𝓝 L)) :
    Tendsto (fun n => ∑ B ∈ (P n).powerset,
      jointBernoulliMass (P n) (fun p => 1/(p:ℝ)) B *
        exp (-s*∑ p ∈ B, w n p)) atTop (𝓝 (exp L)) := by
  have eventual : ∀ᶠ n in atTop, (∑ p ∈ P n, 1/(p:ℝ)) ≤ log (1/c)+1 := by
    filter_upwards [grow.eventually (joint_actual_eventual_mass_bound c cp cu)] with n hn
    exact hn (P n) (sub n)
  obtain ⟨N,hN⟩ := eventually_atTop.mp eventual
  let C := max (log (1/c)+1) 0 + ∑ n ∈ range N, ∑ p ∈ P n, 1/(p:ℝ)
  have nonneg (n : ℕ) : 0 ≤ ∑ p ∈ P n, 1/(p:ℝ) :=
    sum_nonneg fun _ _ => by positivity
  have total (n : ℕ) : (∑ p ∈ P n, 1/(p:ℝ)) ≤ C := by
    by_cases hn : N ≤ n
    · exact (hN n hn).trans ((le_max_left _ _).trans
        (le_add_of_nonneg_right (sum_nonneg fun m _ => nonneg m)))
    · have lo := single_le_sum (fun m (_ : m ∈ range N) => nonneg m)
        (mem_range.mpr (by omega : n < N))
      exact lo.trans (le_add_of_nonneg_left (le_max_right _ _))
  have small : Tendsto (fun n => exp ((-c)*t n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (by linarith : -c < 0)).mpr grow)
  have h := joint_independent_laplace_limit P w s L sp
    (fun n p hp => by
      have pp := ((joint_actual_prime_band_mem c 1 (t n) p).mp (sub n hp)).1
      exact_mod_cast pp.one_lt.le)
    wp (fun n => exp ((-c)*t n)) C small
    (fun _ => (exp_pos _).le)
    (fun n p hp => joint_actual_reciprocal_cutoff c (t n) (P n) (sub n) p hp)
    total intensity
  simpa only [jointBernoulliMass] using h

/-- The arithmetic interpolation error vanishes uniformly on the actual
closed bands, for all prices and hinge thresholds and the actual floor X. -/
theorem joint_actual_lower_hinge_transfer (c : ℝ) (cp : 0 < c) (cu : c < 1)
    (ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ P ⊆ jointActualPrimeBand c 1 t,
      ∀ w : ℕ → ℝ, (∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) → ∀ d : ℝ,
      let N := ⌊exp t⌋₊
      let S := P.powerset.filter (fun D => D.prod id ≤ N)
      let L := fun B : Finset ℕ => max (B.sum w-d-1) 0
      |(∑ D ∈ S, maskDelta L D/((D.prod id:ℕ):ℝ)) -
        (∑ b ∈ window 0 N, L (P.filter (· ∣ b)))/(N:ℝ)| < ε := by
  obtain ⟨Z,hZ⟩ := lower_hinge_transfer_uniform (log (1/c)+1) ε ep
  have cutoff : Tendsto (fun t : ℝ => exp (c*t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos cp).mpr tendsto_id)
  filter_upwards [joint_actual_eventual_mass_bound c cp cu,
    cutoff.eventually_ge_atTop (Z:ℝ),eventually_ge_atTop (0:ℝ)] with t mass lower tp
  intro P sub w wp d N S L
  have np : 0 < N := by
    have e : (1:ℝ) ≤ exp t := Real.one_le_exp_iff.mpr tp
    have h : 1 ≤ ⌊exp t⌋₊ := Nat.le_floor e
    exact lt_of_lt_of_le Nat.zero_lt_one h
  exact hZ P N np
    (fun p hp => ((joint_actual_prime_band_mem c 1 t p).mp (sub hp)).1)
    (fun p hp => by
      have h := lower.trans (((joint_actual_prime_band_mem c 1 t p).mp (sub hp)).2.1)
      exact_mod_cast h)
    (mass P sub) w wp d

end
end Erdos708
