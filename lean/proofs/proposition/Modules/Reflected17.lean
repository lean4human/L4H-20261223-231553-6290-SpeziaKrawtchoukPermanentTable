import Target
import Reflected17Blocks0Part0
import Reflected17Blocks0Part1
import Reflected17Blocks0Part2
import Reflected17Blocks0Part3
import Reflected17Blocks1Part0
import Reflected17Blocks1Part1
import Reflected17Blocks1Part2
import Reflected17Blocks1Part3

open Reflected17

private theorem matrixRows : (List.finRange 17).map (fun i => List.ofFn (reordered i)) =
    [1,-8,28,-56,70,-56,28,-8,1,0,0,0,0,0,0,0,0] :: reflectedRows (prefixPairs ++ suffixPairs) := by decide +kernel
private theorem initialTotals : ([1,-8,28,-56,70,-56,28,-8,1,0,0,0,0,0,0,0,0] :: reflectedRows (prefixPairs ++ suffixPairs)).foldl (List.zipWith (· + ·))
    (List.replicate 17 0) = totalsEven0 ++ totalsOdd := by decide +kernel
private theorem centerSub :
    listSubtract (totalsEven0 ++ totalsOdd) [1,-8,28,-56,70,-56,28,-8,1,0,0,0,0,0,0,0,0] = totalsEven1 ++ totalsOdd :=
  by decide +kernel
private theorem rowLengths0 : ∀ p ∈ prefixPairs ++ suffixPairs,
    totalsEven0.length = p.1.length ∧ totalsOdd.length = p.2.length := by
  unfold prefixPairs suffixPairs
  intro p hp
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem subtotal0 :
    evaluateReflected (prefixPairs ++ suffixPairs) totalsEven0 totalsOdd = 3519445627261263237452700291392518225920 := by
  rw [evaluateReflected_blocks, groupFlags]
  simp only [List.map_append, List.sum_append, Reflected17.blockSum0Part0, Reflected17.blockSum0Part1, Reflected17.blockSum0Part2, Reflected17.blockSum0Part3]
  decide +kernel

private theorem rowLengths1 : ∀ p ∈ prefixPairs ++ suffixPairs,
    totalsEven1.length = p.1.length ∧ totalsOdd.length = p.2.length := by
  unfold prefixPairs suffixPairs
  intro p hp
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem subtotal1 :
    evaluateReflected (prefixPairs ++ suffixPairs) totalsEven1 totalsOdd = 3515769881413190052648695057851959214080 := by
  rw [evaluateReflected_blocks, groupFlags]
  simp only [List.map_append, List.sum_append, Reflected17.blockSum1Part0, Reflected17.blockSum1Part1, Reflected17.blockSum1Part2, Reflected17.blockSum1Part3]
  decide +kernel

theorem spezia_permanent17 : (speziaMatrix 17).permanent = 3675745848073184804005233540559011840 := by
  rw [← permanent_reordered, ← ryserEval_correct]
  simp only [ryserEval, matrixRows, initialTotals]
  change ryserTree (totalsEven0 ++ totalsOdd) (reflectedRows (prefixPairs ++ suffixPairs)) -
    ryserTree (listSubtract (totalsEven0 ++ totalsOdd) [1,-8,28,-56,70,-56,28,-8,1,0,0,0,0,0,0,0,0])
      (reflectedRows (prefixPairs ++ suffixPairs)) = _
  rw [centerSub, ← evaluateReflected_correct _ _ _ rowLengths0,
    ← evaluateReflected_correct _ _ _ rowLengths1, subtotal0, subtotal1]
  decide +kernel
