import Target
import Reflected16Blocks0Part0
import Reflected16Blocks0Part1
import Reflected16Blocks0Part2
import Reflected16Blocks0Part3
import Reflected16Blocks0Part4
import Reflected16Blocks0Part5
import Reflected16Blocks0Part6
import Reflected16Blocks0Part7

open Reflected16

private theorem matrixRows : (List.finRange 16).map (fun i => List.ofFn (reordered i)) =
    reflectedRows (prefixPairs ++ suffixPairs) := by decide +kernel
private theorem initialTotals : (reflectedRows (prefixPairs ++ suffixPairs)).foldl (List.zipWith (· + ·))
    (List.replicate 16 0) = totalsEven0 ++ totalsOdd := by decide +kernel
private theorem rowLengths0 : ∀ p ∈ prefixPairs ++ suffixPairs,
    totalsEven0.length = p.1.length ∧ totalsOdd.length = p.2.length := by
  unfold prefixPairs suffixPairs
  intro p hp
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem subtotal0 :
    evaluateReflected (prefixPairs ++ suffixPairs) totalsEven0 totalsOdd = 279549743774208227086317226131456 := by
  rw [evaluateReflected_blocks, groupFlags]
  simp only [List.map_append, List.sum_append, Reflected16.blockSum0Part0, Reflected16.blockSum0Part1, Reflected16.blockSum0Part2, Reflected16.blockSum0Part3, Reflected16.blockSum0Part4, Reflected16.blockSum0Part5, Reflected16.blockSum0Part6, Reflected16.blockSum0Part7]
  decide +kernel

theorem spezia_permanent16 : (speziaMatrix 16).permanent = 279549743774208227086317226131456 := by
  rw [← permanent_reordered, ← ryserEval_correct]
  simp only [ryserEval, matrixRows, initialTotals]
  rw [← evaluateReflected_correct _ _ _ rowLengths0, subtotal0]
