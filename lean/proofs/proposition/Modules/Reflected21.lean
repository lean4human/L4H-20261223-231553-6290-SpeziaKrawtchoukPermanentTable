import Target
import Reflected21Blocks0Part0
import Reflected21Blocks0Part1
import Reflected21Blocks0Part2
import Reflected21Blocks0Part3
import Reflected21Blocks0Part4
import Reflected21Blocks0Part5
import Reflected21Blocks0Part6
import Reflected21Blocks0Part7
import Reflected21Blocks0Part8
import Reflected21Blocks0Part9
import Reflected21Blocks0Part10
import Reflected21Blocks0Part11
import Reflected21Blocks0Part12
import Reflected21Blocks0Part13
import Reflected21Blocks0Part14
import Reflected21Blocks0Part15
import Reflected21Blocks0Part16
import Reflected21Blocks0Part17
import Reflected21Blocks0Part18
import Reflected21Blocks0Part19
import Reflected21Blocks0Part20
import Reflected21Blocks0Part21
import Reflected21Blocks0Part22
import Reflected21Blocks0Part23
import Reflected21Blocks0Part24
import Reflected21Blocks0Part25
import Reflected21Blocks0Part26
import Reflected21Blocks0Part27
import Reflected21Blocks0Part28
import Reflected21Blocks0Part29
import Reflected21Blocks0Part30
import Reflected21Blocks0Part31
import Reflected21Blocks0Part32
import Reflected21Blocks0Part33
import Reflected21Blocks0Part34
import Reflected21Blocks0Part35
import Reflected21Blocks0Part36
import Reflected21Blocks0Part37
import Reflected21Blocks0Part38
import Reflected21Blocks0Part39
import Reflected21Blocks0Part40
import Reflected21Blocks0Part41
import Reflected21Blocks0Part42
import Reflected21Blocks1Part0
import Reflected21Blocks1Part1
import Reflected21Blocks1Part2
import Reflected21Blocks1Part3
import Reflected21Blocks1Part4
import Reflected21Blocks1Part5
import Reflected21Blocks1Part6
import Reflected21Blocks1Part7
import Reflected21Blocks1Part8
import Reflected21Blocks1Part9
import Reflected21Blocks1Part10
import Reflected21Blocks1Part11
import Reflected21Blocks1Part12
import Reflected21Blocks1Part13
import Reflected21Blocks1Part14
import Reflected21Blocks1Part15
import Reflected21Blocks1Part16
import Reflected21Blocks1Part17
import Reflected21Blocks1Part18
import Reflected21Blocks1Part19
import Reflected21Blocks1Part20
import Reflected21Blocks1Part21
import Reflected21Blocks1Part22
import Reflected21Blocks1Part23
import Reflected21Blocks1Part24
import Reflected21Blocks1Part25
import Reflected21Blocks1Part26
import Reflected21Blocks1Part27
import Reflected21Blocks1Part28
import Reflected21Blocks1Part29
import Reflected21Blocks1Part30
import Reflected21Blocks1Part31
import Reflected21Blocks1Part32
import Reflected21Blocks1Part33
import Reflected21Blocks1Part34
import Reflected21Blocks1Part35
import Reflected21Blocks1Part36
import Reflected21Blocks1Part37
import Reflected21Blocks1Part38
import Reflected21Blocks1Part39
import Reflected21Blocks1Part40
import Reflected21Blocks1Part41
import Reflected21Blocks1Part42

open Reflected21

private theorem matrixRows : (List.finRange 21).map (fun i => List.ofFn (reordered i)) =
    [1,-10,45,-120,210,-252,210,-120,45,-10,1,0,0,0,0,0,0,0,0,0,0] :: reflectedRows (prefixPairs ++ suffixPairs) := by decide +kernel
private theorem initialTotals : ([1,-10,45,-120,210,-252,210,-120,45,-10,1,0,0,0,0,0,0,0,0,0,0] :: reflectedRows (prefixPairs ++ suffixPairs)).foldl (List.zipWith (· + ·))
    (List.replicate 21 0) = totalsEven0 ++ totalsOdd := by decide +kernel
private theorem centerSub :
    listSubtract (totalsEven0 ++ totalsOdd) [1,-10,45,-120,210,-252,210,-120,45,-10,1,0,0,0,0,0,0,0,0,0,0] = totalsEven1 ++ totalsOdd :=
  by decide +kernel
private theorem rowLengths0 : ∀ p ∈ prefixPairs ++ suffixPairs,
    totalsEven0.length = p.1.length ∧ totalsOdd.length = p.2.length := by
  unfold prefixPairs suffixPairs
  intro p hp
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem subtotal0 :
    evaluateReflected (prefixPairs ++ suffixPairs) totalsEven0 totalsOdd = 10543952964322446010671989165609363245573902642835316960919552 := by
  rw [evaluateReflected_blocks, groupFlags]
  simp only [List.map_append, List.sum_append, Reflected21.blockSum0Part0, Reflected21.blockSum0Part1, Reflected21.blockSum0Part2, Reflected21.blockSum0Part3, Reflected21.blockSum0Part4, Reflected21.blockSum0Part5, Reflected21.blockSum0Part6, Reflected21.blockSum0Part7, Reflected21.blockSum0Part8, Reflected21.blockSum0Part9, Reflected21.blockSum0Part10, Reflected21.blockSum0Part11, Reflected21.blockSum0Part12, Reflected21.blockSum0Part13, Reflected21.blockSum0Part14, Reflected21.blockSum0Part15, Reflected21.blockSum0Part16, Reflected21.blockSum0Part17, Reflected21.blockSum0Part18, Reflected21.blockSum0Part19, Reflected21.blockSum0Part20, Reflected21.blockSum0Part21, Reflected21.blockSum0Part22, Reflected21.blockSum0Part23, Reflected21.blockSum0Part24, Reflected21.blockSum0Part25, Reflected21.blockSum0Part26, Reflected21.blockSum0Part27, Reflected21.blockSum0Part28, Reflected21.blockSum0Part29, Reflected21.blockSum0Part30, Reflected21.blockSum0Part31, Reflected21.blockSum0Part32, Reflected21.blockSum0Part33, Reflected21.blockSum0Part34, Reflected21.blockSum0Part35, Reflected21.blockSum0Part36, Reflected21.blockSum0Part37, Reflected21.blockSum0Part38, Reflected21.blockSum0Part39, Reflected21.blockSum0Part40, Reflected21.blockSum0Part41, Reflected21.blockSum0Part42]
  decide +kernel

private theorem rowLengths1 : ∀ p ∈ prefixPairs ++ suffixPairs,
    totalsEven1.length = p.1.length ∧ totalsOdd.length = p.2.length := by
  unfold prefixPairs suffixPairs
  intro p hp
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem subtotal1 :
    evaluateReflected (prefixPairs ++ suffixPairs) totalsEven1 totalsOdd = 10534117113802233668056229349568783832365131998882872267112448 := by
  rw [evaluateReflected_blocks, groupFlags]
  simp only [List.map_append, List.sum_append, Reflected21.blockSum1Part0, Reflected21.blockSum1Part1, Reflected21.blockSum1Part2, Reflected21.blockSum1Part3, Reflected21.blockSum1Part4, Reflected21.blockSum1Part5, Reflected21.blockSum1Part6, Reflected21.blockSum1Part7, Reflected21.blockSum1Part8, Reflected21.blockSum1Part9, Reflected21.blockSum1Part10, Reflected21.blockSum1Part11, Reflected21.blockSum1Part12, Reflected21.blockSum1Part13, Reflected21.blockSum1Part14, Reflected21.blockSum1Part15, Reflected21.blockSum1Part16, Reflected21.blockSum1Part17, Reflected21.blockSum1Part18, Reflected21.blockSum1Part19, Reflected21.blockSum1Part20, Reflected21.blockSum1Part21, Reflected21.blockSum1Part22, Reflected21.blockSum1Part23, Reflected21.blockSum1Part24, Reflected21.blockSum1Part25, Reflected21.blockSum1Part26, Reflected21.blockSum1Part27, Reflected21.blockSum1Part28, Reflected21.blockSum1Part29, Reflected21.blockSum1Part30, Reflected21.blockSum1Part31, Reflected21.blockSum1Part32, Reflected21.blockSum1Part33, Reflected21.blockSum1Part34, Reflected21.blockSum1Part35, Reflected21.blockSum1Part36, Reflected21.blockSum1Part37, Reflected21.blockSum1Part38, Reflected21.blockSum1Part39, Reflected21.blockSum1Part40, Reflected21.blockSum1Part41, Reflected21.blockSum1Part42]
  decide +kernel

theorem spezia_permanent21 : (speziaMatrix 21).permanent = 9835850520212342615759816040579413208770643952444693807104 := by
  rw [← permanent_reordered, ← ryserEval_correct]
  simp only [ryserEval, matrixRows, initialTotals]
  change ryserTree (totalsEven0 ++ totalsOdd) (reflectedRows (prefixPairs ++ suffixPairs)) -
    ryserTree (listSubtract (totalsEven0 ++ totalsOdd) [1,-10,45,-120,210,-252,210,-120,45,-10,1,0,0,0,0,0,0,0,0,0,0])
      (reflectedRows (prefixPairs ++ suffixPairs)) = _
  rw [centerSub, ← evaluateReflected_correct _ _ _ rowLengths0,
    ← evaluateReflected_correct _ _ _ rowLengths1, subtotal0, subtotal1]
  decide +kernel
