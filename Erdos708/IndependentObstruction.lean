import Erdos708.PrimeLog
import Erdos708.Factors
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Erdos708
open Finset

/-- Actual source rows from (3.2), with a general finite prime band. -/
def obstructionRows (P : Finset ℕ) (T d : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  P.sigma (fun p=>Ioc (T/2/(p*d)) (T/(p*d)))

def obstructionSource (P : Finset ℕ) (T d : ℕ) : Finset ℕ :=
  (obstructionRows P T d).image (fun i=>i.1*d*i.2)

private theorem obstruction_row_bounds {P : Finset ℕ} {T d : ℕ}
    (dp : 0<d) (prime : ∀ p∈P,p.Prime)
    (large : ∀ p∈P,T<p^2)
    (i : Σ _ : ℕ,ℕ) (hi : i∈obstructionRows P T d) :
    Nat.Prime i.1 ∧ (0 < i.2) ∧ (T / 2 < i.1 * d * i.2) ∧
      (i.1 * d * i.2 ≤ T) ∧ (d * i.2 < i.1) := by
  obtain ⟨ip,iu⟩ := mem_sigma.mp hi
  obtain ⟨lo,up⟩ := mem_Ioc.mp iu
  have pp := prime i.1 ip
  have qp := Nat.mul_pos pp.pos dp
  have lower := (Nat.div_lt_iff_lt_mul qp).mp lo
  have upper := (Nat.le_div_iff_mul_le qp).mp up
  rw [Nat.mul_comm i.2] at lower upper
  have small : d * i.2 < i.1 := by
    by_contra no
    have l : i.1≤d*i.2 := by omega
    have h := Nat.mul_le_mul_left i.1 l
    have bad := large i.1 ip
    rw [pow_two] at bad
    rw [← Nat.mul_assoc] at h
    omega
  exact ⟨pp,lt_of_le_of_lt (Nat.zero_le _) lo,lower,upper,small⟩

/-- The large prime is uniquely identifiable in each source integer.
Thus the indexed rows are distinct integers, not a multiset of modules. -/
theorem obstruction_source_card (P : Finset ℕ) (T d : ℕ)
    (dp : 0<d) (prime : ∀ p∈P,p.Prime)
    (large : ∀ p∈P,T<p^2) :
    (obstructionSource P T d).card =
      ∑ p∈P,(T/(p*d)-T/2/(p*d)) := by
  classical
  unfold obstructionSource
  rw [card_image_of_injOn]
  · simp [obstructionRows,card_sigma,Nat.card_Ioc]
  · intro i hi j hj eq
    obtain ⟨ip,iu,il,ih,is⟩ := obstruction_row_bounds dp prime large i hi
    obtain ⟨jp,ju,jl,jh,js⟩ := obstruction_row_bounds dp prime large j hj
    change i.1*d*i.2=j.1*d*j.2 at eq
    have ij : i.1∣j.1*(d*j.2) := by
      rw [← Nat.mul_assoc,← eq,Nat.mul_assoc]
      exact dvd_mul_right _ _
    have ji : j.1∣i.1*(d*i.2) := by
      rw [← Nat.mul_assoc,eq,Nat.mul_assoc]
      exact dvd_mul_right _ _
    have same : i.1=j.1 := by
      rcases ip.dvd_mul.mp ij with h|h
      · exact (Nat.prime_dvd_prime_iff_eq ip jp).mp h
      rcases jp.dvd_mul.mp ji with h'|h'
      · exact ((Nat.prime_dvd_prime_iff_eq jp ip).mp h').symm
      have ile := Nat.le_of_dvd (Nat.mul_pos dp ju) h
      have jle := Nat.le_of_dvd (Nat.mul_pos dp iu) h'
      omega
    have vals : i.2=j.2 := by
      rw [same] at eq
      exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos jp.pos dp) eq
    cases i with
    | mk p u =>
      cases j with
      | mk q v =>
        dsimp at same vals
        subst q
        subst v
        rfl

/-- The floor errors cost at most one row per prime. This proves the
arithmetic count in (3.3) before the asymptotic prime-band estimate. -/
theorem obstruction_source_lower (P : Finset ℕ) (T d : ℕ)
    (dp : 0<d) (prime : ∀ p∈P,p.Prime)
    (large : ∀ p∈P,T<p^2) :
    (T:ℝ)/(2*d)*(∑ p∈P,1/(p:ℝ))-(P.card:ℝ) ≤
      (obstructionSource P T d).card := by
  rw [obstruction_source_card P T d dp prime large,Nat.cast_sum]
  have each (p : ℕ) (hp : p∈P) :
      (T:ℝ)/(2*d)*(1/(p:ℝ))-1≤((T/(p*d)-T/2/(p*d):ℕ):ℝ) := by
    have qp := Nat.mul_pos (prime p hp).pos dp
    have qr : (0:ℝ)<(p*d:ℕ) := by exact_mod_cast qp
    have cut : T/2/(p*d)≤T/(p*d) := Nat.div_le_div_right (Nat.div_le_self _ _)
    rw [Nat.cast_sub cut]
    have fl : (T:ℝ)/(p*d:ℕ) < ((T/(p*d):ℕ):ℝ)+1 := by
      apply (div_lt_iff₀ qr).mpr
      exact_mod_cast (Nat.div_lt_iff_lt_mul qp).mp (Nat.lt_succ_self (T/(p*d)))
    have fu : ((T/2/(p*d):ℕ):ℝ)≤(T:ℝ)/(2*(p*d:ℕ)) := by
      apply (le_div_iff₀ (by positivity)).mpr
      have h1 := Nat.div_mul_le_self (T/2) (p*d)
      have h2 := Nat.div_mul_le_self T 2
      have h3 := (Nat.mul_le_mul_right 2 h1).trans h2
      exact_mod_cast (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h3 :
        T/2/(p*d)*(2*(p*d))≤T)
    have e : (T:ℝ)/(2*d)*(1/(p:ℝ))=(T:ℝ)/(p*d:ℕ)-(T:ℝ)/(2*(p*d:ℕ)) := by
      push_cast
      field_simp [(prime p hp).ne_zero,dp.ne']
      ring
    rw [e]
    linarith
  calc
    _ = ∑ p∈P,((T:ℝ)/(2*d)*(1/(p:ℝ))-1) := by
      rw [sum_sub_distrib,← mul_sum]
      simp
    _ ≤ _ := sum_le_sum each

/-- All labels of the constructed bank contain the common factor d;
the prime part is larger than the entire remaining cofactor. -/
theorem obstruction_row_split (P : Finset ℕ) (T d : ℕ)
    (dp : 0<d) (prime : ∀ p∈P,p.Prime)
    (large : ∀ p∈P,T<p^2)
    (i : Σ _ : ℕ,ℕ) (hi : i∈obstructionRows P T d) :
    Nat.Prime i.1 ∧ (d ∣ d * i.2) ∧ (d * i.2 < i.1) ∧
      (i.1 * (d * i.2) ∈ obstructionSource P T d) ∧
      (T / 2 < i.1 * (d * i.2)) ∧ (i.1 * (d * i.2) ≤ T) := by
  obtain ⟨ip,iu,lo,up,small⟩ := obstruction_row_bounds dp prime large i hi
  exact ⟨ip,dvd_mul_right _ _,small,mem_image.mpr ⟨i,hi,by ring⟩,
    by simpa [Nat.mul_assoc] using lo,by simpa [Nat.mul_assoc] using up⟩

end Erdos708
