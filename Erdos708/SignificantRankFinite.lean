import Erdos708.MixedAnchorReduction

namespace Erdos708

theorem significant_rank_abstract_configuration :
    (∀ n m : ℕ, 2 ≤ n+m →
      35*n+20*m+(if 2 ≤ n then 35 else 20) ≤ 100 →
        3*n+m ≤ 5) ∧
    (1/5:ℚ)+4/5+2*(3/5)+1/5 = 12/5 ∧
    (7/20:ℚ)+(7/20)+1/5+3/100 < 1 ∧
    (1/5:ℚ)+3/5 < 1 ∧ (3/5:ℚ)+4/5 > 1 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  intro n m hn h
  split_ifs at h <;> omega

theorem significant_rank_pruning_margin (X δ : ℝ)
    (dp : 0 < δ) (du : δ ≤ 1) (h : 2+δ < X) :
    2+δ/2 < (1-δ/64)*(X-δ/8) := by
  have c : 0 < 1-δ/64 := by linarith
  have h' := mul_lt_mul_of_pos_left (show 2+δ-δ/8 < X-δ/8 by linarith) c
  have q := mul_nonneg dp.le (sub_nonneg.mpr du)
  nlinarith only [h',q,dp]

end Erdos708
