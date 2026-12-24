import MoreEntries
import Reflected16

theorem speziaTable_at_most_21_except_17_20_21 (n : ℕ) (bound : n ≤ 21)
    (h17 : n ≠ 17) (h20 : n ≠ 20) (h21 : n ≠ 21) :
    speziaTable[n]? = some (speziaMatrix n).permanent := by
  by_cases h16 : n = 16
  · subst n
    rw [spezia_permanent16]
    rfl
  · exact speziaTable_at_most_21_of_remaining n bound h16 h17 h20 h21
