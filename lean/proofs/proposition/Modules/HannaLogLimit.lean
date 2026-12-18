import HannaLog
import HannaScaledFinal

namespace HannaLog

open Filter

private noncomputable def factor (n : ℕ) : ℝ :=
  (1 - (1 / (n : ℝ))^2 / 4) / (1 + 1 / (n : ℝ))

private theorem factor_limit : Tendsto factor atTop (nhds 1) := by
  have hz := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have ho : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  have ht := (ho.sub ((hz.pow 2).div_const 4)).div (ho.add hz) (by norm_num)
  simp only [zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero, add_zero, div_one] at ht
  exact ht

private theorem normalize (n : ℕ) (hn : 2 ≤ n) :
    factor n * ((Hanna.a 4 n : ℝ) / ((4 : ℝ)^n * (n.factorial : ℝ)^2)) =
    (transform canonical n : ℝ) /
      ((4 : ℝ)^n * (n.factorial : ℝ) * ((n+1).factorial : ℝ)) := by
  have hn' : (0 : ℝ) < n := by positivity
  have hn'' : (0 : ℝ) < n + 1 := by positivity
  rw [transform, ite_eq_right (by omega), canonical, Nat.factorial_succ]
  unfold factor
  simp only [sq]
  push_cast
  field_simp

theorem normalized_limit (A : ℕ → ℚ) (ha : IsSequence A) :
    ∃ L : ℝ, L ≠ 0 ∧ Tendsto
      (fun n : ℕ => (A n : ℝ) /
        ((4 : ℝ)^n * (n.factorial : ℝ) * ((n+1).factorial : ℝ))) atTop (nhds L) := by
  rw [unique_sequence A ha]
  obtain ⟨L, hL, ht⟩ := Hanna.scaled_result 4 rfl
  refine ⟨L, hL, ?_⟩
  have h := factor_limit.mul ht
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  exact normalize n hn

end HannaLog
