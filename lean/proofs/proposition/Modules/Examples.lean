import Target
import Mathlib


theorem examples :
  speziaMatrix 1 = !![1] ∧
  speziaMatrix 2 = !![1, 1; 1, -1] ∧
  speziaMatrix 3 = !![1, 1, 1; 2, 0, -2; 1, -1, 1] ∧
  speziaMatrix 4 = !![1, 1, 1, 1; 3, 1, -1, -3; 3, -1, -1, 3; 1, -1, 1, -1] := by
  refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide +kernel

theorem eq0 : (speziaMatrix 0).permanent = 1 := Matrix.permanent_isEmpty
theorem eq1 : (speziaMatrix 1).permanent = 1 := by decide +kernel
