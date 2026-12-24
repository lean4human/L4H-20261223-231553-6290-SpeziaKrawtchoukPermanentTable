import RyserEval
import Mathlib.Algebra.BigOperators.Group.List.Basic

def ryserPrefixTotals (totals : List ℤ) : List (List ℤ) → List (ℤ × List ℤ)
  | [] => [(1, totals)]
  | row :: rows =>
    ryserPrefixTotals totals rows ++
      (ryserPrefixTotals (List.zipWith (· - ·) totals row) rows).map (fun p => (-p.1, p.2))

private theorem sum_negmap (terms : List (ℤ × List ℤ)) (f : List ℤ → ℤ) :
    (terms.map (fun p => -p.1 * f p.2)).sum = -(terms.map (fun p => p.1 * f p.2)).sum := by
  induction terms with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, neg_mul, neg_add]

theorem ryserTree_split (totals : List ℤ) (prefixRows suffixRows : List (List ℤ)) :
    ryserTree totals (prefixRows ++ suffixRows) =
      ((ryserPrefixTotals totals prefixRows).map (fun p => p.1 * ryserTree p.2 suffixRows)).sum := by
  induction prefixRows generalizing totals with
  | nil => simp [ryserPrefixTotals]
  | cons i rows ih =>
    simp only [List.cons_append, ryserTree, ryserPrefixTotals, List.map_append, List.map_map,
      List.sum_append, Function.comp_def, ih]
    rw [sum_negmap _ (fun x => ryserTree x suffixRows), sub_eq_add_neg]
