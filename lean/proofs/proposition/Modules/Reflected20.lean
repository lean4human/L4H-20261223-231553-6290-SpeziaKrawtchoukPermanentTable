import Target
import Reflected20Blocks0Part0
import Reflected20Blocks0Part1
import Reflected20Blocks0Part2
import Reflected20Blocks0Part3
import Reflected20Blocks0Part4
import Reflected20Blocks0Part5
import Reflected20Blocks0Part6
import Reflected20Blocks0Part7
import Reflected20Blocks0Part8
import Reflected20Blocks0Part9
import Reflected20Blocks0Part10
import Reflected20Blocks0Part11
import Reflected20Blocks0Part12
import Reflected20Blocks0Part13
import Reflected20Blocks0Part14
import Reflected20Blocks0Part15
import Reflected20Blocks0Part16
import Reflected20Blocks0Part17
import Reflected20Blocks0Part18
import Reflected20Blocks0Part19
import Reflected20Blocks0Part20
import Reflected20Blocks0Part21
import Reflected20Blocks0Part22
import Reflected20Blocks0Part23
import Reflected20Blocks0Part24
import Reflected20Blocks0Part25
import Reflected20Blocks0Part26
import Reflected20Blocks0Part27
import Reflected20Blocks0Part28
import Reflected20Blocks0Part29
import Reflected20Blocks0Part30
import Reflected20Blocks0Part31

open Reflected20

private theorem matrixRows : (List.finRange 20).map (fun i => List.ofFn (reordered i)) =
    reflectedRows (prefixPairs ++ suffixPairs) := by decide +kernel
private theorem initialTotals : (reflectedRows (prefixPairs ++ suffixPairs)).foldl (List.zipWith (· + ·))
    (List.replicate 20 0) = totalsEven0 ++ totalsOdd := by decide +kernel
private theorem rowLengths0 : ∀ p ∈ prefixPairs ++ suffixPairs,
    totalsEven0.length = p.1.length ∧ totalsOdd.length = p.2.length := by
  unfold prefixPairs suffixPairs
  intro p hp
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem subtotal0 :
    evaluateReflected (prefixPairs ++ suffixPairs) totalsEven0 totalsOdd = 7627800343162470610551615645522436123639409213964288 := by
  rw [evaluateReflected_blocks, groupFlags]
  simp only [List.map_append, List.sum_append, Reflected20.blockSum0Part0, Reflected20.blockSum0Part1, Reflected20.blockSum0Part2, Reflected20.blockSum0Part3, Reflected20.blockSum0Part4, Reflected20.blockSum0Part5, Reflected20.blockSum0Part6, Reflected20.blockSum0Part7, Reflected20.blockSum0Part8, Reflected20.blockSum0Part9, Reflected20.blockSum0Part10, Reflected20.blockSum0Part11, Reflected20.blockSum0Part12, Reflected20.blockSum0Part13, Reflected20.blockSum0Part14, Reflected20.blockSum0Part15, Reflected20.blockSum0Part16, Reflected20.blockSum0Part17, Reflected20.blockSum0Part18, Reflected20.blockSum0Part19, Reflected20.blockSum0Part20, Reflected20.blockSum0Part21, Reflected20.blockSum0Part22, Reflected20.blockSum0Part23, Reflected20.blockSum0Part24, Reflected20.blockSum0Part25, Reflected20.blockSum0Part26, Reflected20.blockSum0Part27, Reflected20.blockSum0Part28, Reflected20.blockSum0Part29, Reflected20.blockSum0Part30, Reflected20.blockSum0Part31]
  decide +kernel

theorem spezia_permanent20 : (speziaMatrix 20).permanent = 7627800343162470610551615645522436123639409213964288 := by
  rw [← permanent_reordered, ← ryserEval_correct]
  simp only [ryserEval, matrixRows, initialTotals]
  rw [← evaluateReflected_correct _ _ _ rowLengths0, subtotal0]
