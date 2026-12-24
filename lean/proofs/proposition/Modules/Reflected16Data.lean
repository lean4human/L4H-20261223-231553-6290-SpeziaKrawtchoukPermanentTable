import Target
import SplitFactored

namespace Reflected16

def rowIndex (i : Fin 16) : Fin 16 :=
  ([0,15,1,14,2,13,3,12,4,11,5,10,6,9,7,8] : List (Fin 16)).get (Fin.cast (by rfl) i)
def colIndex (i : Fin 16) : Fin 16 :=
  ([0,2,4,6,8,10,12,14,1,3,5,7,9,11,13,15] : List (Fin 16)).get (Fin.cast (by rfl) i)
noncomputable def rowsPerm : Equiv.Perm (Fin 16) := Equiv.ofBijective rowIndex (by decide +kernel)
noncomputable def colsPerm : Equiv.Perm (Fin 16) := Equiv.ofBijective colIndex (by decide +kernel)
def reordered : Matrix (Fin 16) (Fin 16) ℤ :=
  fun i j => speziaMatrix 16 (colIndex j) (rowIndex i)
theorem permanent_reordered : reordered.permanent = (speziaMatrix 16).permanent := by
  change (((speziaMatrix 16).transpose.submatrix rowsPerm id).submatrix id colsPerm).permanent = _
  rw [Matrix.permanent_permute_rows, Matrix.permanent_permute_cols, Matrix.permanent_transpose]

def prefixPairs : List ParityPair := [
  ([1,105,1365,5005,6435,3003,455,15], [15,455,3003,6435,5005,1365,105,1]),
  ([1,77,637,1001,-429,-1001,-273,-13], [13,273,1001,429,-1001,-637,-77,-1]),
  ([1,53,221,-143,-429,143,143,11], [11,143,143,-429,-143,221,53,1]),
  ([1,33,21,-187,99,99,-57,-9], [9,57,-99,-99,187,-21,-33,-1]),
  ([1,17,-43,-11,99,-77,7,7], [7,7,-77,99,-11,-43,17,1]),
  ([1,5,-35,65,-45,-1,15,-5], [5,-15,1,45,-65,35,-5,-1])
]
def suffixPairs : List ParityPair := [
  ([1,-3,-3,25,-45,39,-17,3], [3,-17,39,-45,25,-3,-3,1]),
  ([1,-7,21,-35,35,-21,7,-1], [1,-7,21,-35,35,-21,7,-1])
]
def totalsOdd : List ℤ := [0,0,0,0,0,0,0,0]
def totalsEven0 : List ℤ := [16,560,4368,11440,11440,4368,560,16]


def flags0 : List (List Bool) := [[false,false,false,false,false,false],[false,false,false,false,false,true],[false,false,false,false,true,false],[false,false,false,false,true,true],[false,false,false,true,false,false],[false,false,false,true,false,true],[false,false,false,true,true,false],[false,false,false,true,true,true]]

def flags1 : List (List Bool) := [[false,false,true,false,false,false],[false,false,true,false,false,true],[false,false,true,false,true,false],[false,false,true,false,true,true],[false,false,true,true,false,false],[false,false,true,true,false,true],[false,false,true,true,true,false],[false,false,true,true,true,true]]

def flags2 : List (List Bool) := [[false,true,false,false,false,false],[false,true,false,false,false,true],[false,true,false,false,true,false],[false,true,false,false,true,true],[false,true,false,true,false,false],[false,true,false,true,false,true],[false,true,false,true,true,false],[false,true,false,true,true,true]]

def flags3 : List (List Bool) := [[false,true,true,false,false,false],[false,true,true,false,false,true],[false,true,true,false,true,false],[false,true,true,false,true,true],[false,true,true,true,false,false],[false,true,true,true,false,true],[false,true,true,true,true,false],[false,true,true,true,true,true]]

def flags4 : List (List Bool) := [[true,false,false,false,false,false],[true,false,false,false,false,true],[true,false,false,false,true,false],[true,false,false,false,true,true],[true,false,false,true,false,false],[true,false,false,true,false,true],[true,false,false,true,true,false],[true,false,false,true,true,true]]

def flags5 : List (List Bool) := [[true,false,true,false,false,false],[true,false,true,false,false,true],[true,false,true,false,true,false],[true,false,true,false,true,true],[true,false,true,true,false,false],[true,false,true,true,false,true],[true,false,true,true,true,false],[true,false,true,true,true,true]]

def flags6 : List (List Bool) := [[true,true,false,false,false,false],[true,true,false,false,false,true],[true,true,false,false,true,false],[true,true,false,false,true,true],[true,true,false,true,false,false],[true,true,false,true,false,true],[true,true,false,true,true,false],[true,true,false,true,true,true]]

def flags7 : List (List Bool) := [[true,true,true,false,false,false],[true,true,true,false,false,true],[true,true,true,false,true,false],[true,true,true,false,true,true],[true,true,true,true,false,false],[true,true,true,true,false,true],[true,true,true,true,true,false],[true,true,true,true,true,true]]

theorem groupFlags : decisions prefixPairs.length = flags0 ++ flags1 ++ flags2 ++ flags3 ++ flags4 ++ flags5 ++ flags6 ++ flags7 :=
  by decide +kernel

end Reflected16
