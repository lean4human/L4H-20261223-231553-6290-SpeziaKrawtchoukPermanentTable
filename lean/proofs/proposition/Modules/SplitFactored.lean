import ReflectedRyser

def decisions (n : ℕ) : List (List Bool) :=
  match n with
  | 0 => [[]]
  | k+1 => (decisions k).map (false :: ·) ++ (decisions k).map (true :: ·)

def runBlock {α β : Type} (f : α → ℤ) (g : β → ℤ) (x : α) (y : β)
    (suffixOps : List (ReflectedChoice α β)) : List (ReflectedChoice α β) → List Bool →
      List (List (α → α)) → List (List (β → β)) → ℤ
  | [], _, E, O => reflectedFactored f g x y suffixOps E O
  | _, [], _, _ => 0
  | p :: ps, flag :: flags, E, O =>
    if flag then - runBlock f g x y suffixOps ps flags (E ++ [[p.one]]) (O ++ [[p.left,p.right]])
    else runBlock f g x y suffixOps ps flags (E ++ [[id,p.two]]) O

private theorem mapNegSum {α : Type} (xs : List α) (f : α → ℤ) :
    (xs.map fun x => -f x).sum = -(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, neg_add]

theorem runBlock_complete {α β : Type} (f : α → ℤ) (g : β → ℤ) (x : α) (y : β)
    (prefixOps suffixOps : List (ReflectedChoice α β)) (E : List (List (α → α)))
    (O : List (List (β → β))) :
    reflectedFactored f g x y (prefixOps ++ suffixOps) E O =
      ((decisions prefixOps.length).map fun flags => runBlock f g x y suffixOps prefixOps flags E O).sum := by
  induction prefixOps generalizing E O with
  | nil => simp [decisions, runBlock]
  | cons p ps ih =>
    simp only [List.cons_append, reflectedFactored, ih, List.length_cons, decisions, List.map_append,
      List.sum_append, List.map_map, Function.comp_def, runBlock, Bool.false_eq_true,
      ite_false, ite_true]
    rw [mapNegSum, sub_eq_add_neg]

def evaluateReflectedBlock (prefixPairs suffixPairs : List ParityPair) (x y : List ℤ)
    (flags : List Bool) : ℤ :=
  runBlock List.prod List.prod x y (suffixPairs.map reflectedOps) (prefixPairs.map reflectedOps) flags [] []

theorem evaluateReflected_blocks (prefixPairs suffixPairs : List ParityPair) (x y : List ℤ) :
    evaluateReflected (prefixPairs ++ suffixPairs) x y =
      ((decisions prefixPairs.length).map (evaluateReflectedBlock prefixPairs suffixPairs x y)).sum := by
  unfold evaluateReflected evaluateReflectedBlock
  rw [List.map_append, runBlock_complete, List.length_map]
