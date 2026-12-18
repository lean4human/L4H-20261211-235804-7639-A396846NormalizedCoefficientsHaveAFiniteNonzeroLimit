import Target
import HannaLogLimit

/-- Paul D. Hanna, OEIS A396846, third comment. -/
theorem wishpool_solution : wishpool_target_prop := by
  exact ⟨⟨HannaLog.transform HannaLog.canonical, HannaLog.exists_sequence⟩,
    HannaLog.normalized_limit⟩
