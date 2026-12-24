import RyserEval
import Target
import Mathlib.Tactic.FinCases

open scoped Matrix

theorem spezia_matrix1 : speziaMatrix 1 = !![1] := by
  ext i j
  fin_cases i
  fin_cases j
  decide +kernel

theorem spezia_matrix2 : speziaMatrix 2 = !![1, 1; 1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem spezia_matrix3 : speziaMatrix 3 = !![1, 1, 1; 2, 0, -2; 1, -1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem spezia_matrix4 : speziaMatrix 4 = !![1, 1, 1, 1; 3, 1, -1, -3; 3, -1, -1, 3; 1, -1, 1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem spezia_table_through_12 (n : ℕ) (hn : n ≤ 12) :
    speziaTable[n]? = some (speziaMatrix n).permanent := by
  rw [← ryserEval_correct]
  rcases (show ∃ i : Fin 13, i.val = n from ⟨⟨n, by omega⟩, rfl⟩) with ⟨i, rfl⟩
  fin_cases i <;> decide +kernel
