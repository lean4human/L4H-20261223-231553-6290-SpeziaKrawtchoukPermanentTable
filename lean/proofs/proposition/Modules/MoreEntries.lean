import SmallTable
import Reflected13
import Vanishing

/-- The remaining unverified indices are 16, 17, 20 and 21. -/
theorem speziaTable_at_most_21_of_remaining (n : ℕ) (bound : n ≤ 21)
    (h16 : n ≠ 16) (h17 : n ≠ 17) (h20 : n ≠ 20) (h21 : n ≠ 21) :
    speziaTable[n]? = some (speziaMatrix n).permanent := by
  by_cases small : n ≤ 12
  · exact spezia_table_through_12 n small
  by_cases thirteen : n = 13
  · subst n
    rw [spezia_permanent13]
    rfl
  have hn : n = 14 ∨ n = 15 ∨ n = 18 ∨ n = 19 := by omega
  rcases hn with rfl | rfl | rfl | rfl
  all_goals rw [spezia_permanent_vanishes _ (by decide)]; rfl
