import Mathlib

def wishpool_target_prop : Prop :=
  let IsSequence : (ℕ → ℚ) → Prop := fun a =>
    let H : PowerSeries ℚ := PowerSeries.mk fun n =>
      if n ≤ 1 then 1 else (4 * (n : ℚ)) / (4 * (n : ℚ) ^ 2 - 1) * a n
    a 0 = 0 ∧ a 1 = 1 ∧
      PowerSeries.mk a * H = PowerSeries.X * PowerSeries.derivative (R := ℚ) H
  (∃ a : ℕ → ℚ, IsSequence a) ∧
    ∀ a : ℕ → ℚ, IsSequence a →
      ∃ L : ℝ, L ≠ 0 ∧
        Filter.Tendsto
          (fun n : ℕ => (a n : ℝ) /
            ((4 : ℝ) ^ n * (Nat.factorial n : ℝ) * (Nat.factorial (n + 1) : ℝ)))
          Filter.atTop (nhds L)
