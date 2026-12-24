import Target
import SplitFactored

namespace Reflected17

def rowIndex (i : Fin 17) : Fin 17 :=
  ([8,0,16,1,15,2,14,3,13,4,12,5,11,6,10,7,9] : List (Fin 17)).get (Fin.cast (by rfl) i)
def colIndex (i : Fin 17) : Fin 17 :=
  ([0,2,4,6,8,10,12,14,16,1,3,5,7,9,11,13,15] : List (Fin 17)).get (Fin.cast (by rfl) i)
noncomputable def rowsPerm : Equiv.Perm (Fin 17) := Equiv.ofBijective rowIndex (by decide +kernel)
noncomputable def colsPerm : Equiv.Perm (Fin 17) := Equiv.ofBijective colIndex (by decide +kernel)
def reordered : Matrix (Fin 17) (Fin 17) ℤ :=
  fun i j => speziaMatrix 17 (colIndex j) (rowIndex i)
theorem permanent_reordered : reordered.permanent = (speziaMatrix 17).permanent := by
  change (((speziaMatrix 17).transpose.submatrix rowsPerm id).submatrix id colsPerm).permanent = _
  rw [Matrix.permanent_permute_rows, Matrix.permanent_permute_cols, Matrix.permanent_transpose]

def prefixPairs : List ParityPair := [
  ([1,120,1820,8008,12870,8008,1820,120,1], [16,560,4368,11440,11440,4368,560,16]),
  ([1,90,910,2002,0,-2002,-910,-90,-1], [14,350,1638,1430,-1430,-1638,-350,-14]),
  ([1,64,364,0,-858,0,364,64,1], [12,196,364,-572,-572,364,196,12]),
  ([1,42,78,-286,0,286,-78,-42,-1], [10,90,-78,-286,286,78,-90,-10]),
  ([1,24,-36,-88,198,-88,-36,24,1], [8,24,-120,88,88,-120,24,8]),
  ([1,10,-50,66,0,-66,50,-10,-1], [6,-10,-34,110,-110,34,10,-6])
]
def suffixPairs : List ParityPair := [
  ([1,0,-20,64,-90,64,-20,0,1], [4,-20,36,-20,-20,36,-20,4]),
  ([1,-6,14,-14,0,14,-14,6,-1], [2,-14,42,-70,70,-42,14,-2])
]
def totalsOdd : List ℤ := [0,0,0,0,0,0,0,0]
def totalsEven0 : List ℤ := [17,680,6188,19448,24310,12376,2380,136,1]
def totalsEven1 : List ℤ := [16,688,6160,19504,24240,12432,2352,144,0]


def flags0 : List (List Bool) := [[false,false,false,false,false,false],[false,false,false,false,false,true],[false,false,false,false,true,false],[false,false,false,false,true,true],[false,false,false,true,false,false],[false,false,false,true,false,true],[false,false,false,true,true,false],[false,false,false,true,true,true],[false,false,true,false,false,false],[false,false,true,false,false,true],[false,false,true,false,true,false],[false,false,true,false,true,true],[false,false,true,true,false,false],[false,false,true,true,false,true],[false,false,true,true,true,false],[false,false,true,true,true,true]]

def flags1 : List (List Bool) := [[false,true,false,false,false,false],[false,true,false,false,false,true],[false,true,false,false,true,false],[false,true,false,false,true,true],[false,true,false,true,false,false],[false,true,false,true,false,true],[false,true,false,true,true,false],[false,true,false,true,true,true],[false,true,true,false,false,false],[false,true,true,false,false,true],[false,true,true,false,true,false],[false,true,true,false,true,true],[false,true,true,true,false,false],[false,true,true,true,false,true],[false,true,true,true,true,false],[false,true,true,true,true,true]]

def flags2 : List (List Bool) := [[true,false,false,false,false,false],[true,false,false,false,false,true],[true,false,false,false,true,false],[true,false,false,false,true,true],[true,false,false,true,false,false],[true,false,false,true,false,true],[true,false,false,true,true,false],[true,false,false,true,true,true],[true,false,true,false,false,false],[true,false,true,false,false,true],[true,false,true,false,true,false],[true,false,true,false,true,true],[true,false,true,true,false,false],[true,false,true,true,false,true],[true,false,true,true,true,false],[true,false,true,true,true,true]]

def flags3 : List (List Bool) := [[true,true,false,false,false,false],[true,true,false,false,false,true],[true,true,false,false,true,false],[true,true,false,false,true,true],[true,true,false,true,false,false],[true,true,false,true,false,true],[true,true,false,true,true,false],[true,true,false,true,true,true],[true,true,true,false,false,false],[true,true,true,false,false,true],[true,true,true,false,true,false],[true,true,true,false,true,true],[true,true,true,true,false,false],[true,true,true,true,false,true],[true,true,true,true,true,false],[true,true,true,true,true,true]]

theorem groupFlags : decisions prefixPairs.length = flags0 ++ flags1 ++ flags2 ++ flags3 :=
  by decide +kernel

end Reflected17
