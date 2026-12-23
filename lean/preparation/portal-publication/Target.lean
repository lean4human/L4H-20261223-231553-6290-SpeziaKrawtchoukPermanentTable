import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Nat.Choose.Basic

def speziaMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
  ∑ k ∈ Finset.range (min i.val j.val + 1),
    (-1 : ℤ) ^ k * (Nat.choose j.val k : ℤ) *
      (Nat.choose (n - 1 - j.val) (i.val - k) : ℤ)

def speziaTable : List ℤ :=
  [1,1,0,0,24,32,0,0,-8883840,-250675200,0,0,-14604025724682240,292718885826099937280,0,0,279549743774208227086317226131456,3675745848073184804005233540559011840,0,0,7627800343162470610551615645522436123639409213964288,9835850520212342615759816040579413208770643952444693807104]

def wishpool_target_prop : Prop :=
  (∀ n : ℕ, n ≤ 21 → speziaTable[n]? = some (speziaMatrix n).permanent) ∧
  speziaMatrix 1 = !![1] ∧
  speziaMatrix 2 = !![1, 1; 1, -1] ∧
  speziaMatrix 3 = !![1, 1, 1; 2, 0, -2; 1, -1, 1] ∧
  speziaMatrix 4 = !![1, 1, 1, 1; 3, 1, -1, -3; 3, -1, -1, 3; 1, -1, 1, -1]
