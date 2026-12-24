import Target
import NineteenEntries
import Reflected17
import Reflected20
import Reflected21

open scoped Matrix

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_, spezia_matrix1, spezia_matrix2, spezia_matrix3, spezia_matrix4⟩
  intro n bound
  by_cases h17 : n = 17
  · subst n
    rw [spezia_permanent17]
    rfl
  by_cases h20 : n = 20
  · subst n
    rw [spezia_permanent20]
    rfl
  by_cases h21 : n = 21
  · subst n
    rw [spezia_permanent21]
    rfl
  exact speziaTable_at_most_21_except_17_20_21 n bound h17 h20 h21
