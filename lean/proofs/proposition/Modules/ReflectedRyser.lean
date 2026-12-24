import RectangularSum
import RyserEval

abbrev ParityPair := List ℤ × List ℤ

def listSubtract : List ℤ → List ℤ → List ℤ := List.zipWith (· - ·)

def reflectedRows : List ParityPair → List (List ℤ)
  | [] => []
  | (ev, od) :: ps => (ev ++ od) :: (ev ++ od.map Neg.neg) :: reflectedRows ps

def reflectedOps (p : ParityPair) : ReflectedChoice (List ℤ) (List ℤ) where
  two := fun x => listSubtract (listSubtract x p.1) p.1
  one := fun x => listSubtract x p.1
  left := fun y => listSubtract y p.2
  right := fun y => listSubtract y (p.2.map Neg.neg)

private theorem subtract_length {x y : List ℤ} (h : x.length = y.length) :
    (listSubtract x y).length = x.length := by
  simp [listSubtract, List.length_zipWith, h]

private theorem subtract_append {a b c d : List ℤ} (h : a.length = c.length) :
    listSubtract (a ++ b) (c ++ d) = listSubtract a c ++ listSubtract b d :=
  List.zipWith_append h

private theorem subtract_subtract_negative {x y : List ℤ} (h : x.length = y.length) :
    listSubtract (listSubtract x y) (y.map Neg.neg) = x := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [listSubtract]
  | cons a as ih =>
    cases y with
    | nil => simp at h
    | cons b bs =>
      have htail : as.length = bs.length := by simpa using h
      simp only [listSubtract, List.map_cons, List.zipWith_cons_cons]
      change (a - b - -b) :: listSubtract (listSubtract as bs) (bs.map Neg.neg) = a :: as
      rw [ih htail]
      congr 1
      ring

theorem ryserTree_reflected (ps : List ParityPair) (x y : List ℤ)
    (sizes : ∀ p ∈ ps, x.length = p.1.length ∧ y.length = p.2.length) :
    ryserTree (x ++ y) (reflectedRows ps) =
      reflectedDirect List.prod List.prod (ps.map reflectedOps) x y := by
  induction ps generalizing x y with
  | nil => simp [reflectedRows, reflectedDirect, ryserTree]
  | cons p ps ih =>
    obtain ⟨ev, od⟩ := p
    have h : x.length = ev.length ∧ y.length = od.length := sizes (ev, od) (by simp)
    have t : ∀ p ∈ ps, x.length = p.1.length ∧ y.length = p.2.length :=
      fun p hp => sizes p (List.mem_cons_of_mem _ hp)
    have e₁ := subtract_length h.1
    have e₂ := subtract_length (e₁.trans h.1)
    have o₁ := subtract_length h.2
    have o₂ : (listSubtract y (od.map Neg.neg)).length = y.length :=
      subtract_length (by simpa using h.2)
    simp only [reflectedRows, ryserTree, List.map_cons, reflectedDirect, reflectedOps]
    change ryserTree (x ++ y) (reflectedRows ps) -
      ryserTree (listSubtract (x ++ y) (ev ++ od.map Neg.neg)) (reflectedRows ps) -
      (ryserTree (listSubtract (x ++ y) (ev ++ od)) (reflectedRows ps) -
        ryserTree (listSubtract (listSubtract (x ++ y) (ev ++ od)) (ev ++ od.map Neg.neg))
          (reflectedRows ps)) = _
    rw [subtract_append h.1, subtract_append h.1, subtract_append (e₁.trans h.1),
      subtract_subtract_negative h.2]
    rw [ih x y t, ih (listSubtract x ev) (listSubtract y (od.map Neg.neg)),
      ih (listSubtract x ev) (listSubtract y od),
      ih (listSubtract (listSubtract x ev) ev) y]
    · ring
    · simpa only [e₂, e₁] using t
    · simpa only [e₁, o₁] using t
    · simpa only [e₁, o₂] using t

def evaluateReflected (ps : List ParityPair) (x y : List ℤ) : ℤ :=
  reflectedFactored List.prod List.prod x y (ps.map reflectedOps) [] []

theorem evaluateReflected_correct (ps : List ParityPair) (x y : List ℤ)
    (sizes : ∀ p ∈ ps, x.length = p.1.length ∧ y.length = p.2.length) :
    evaluateReflected ps x y = ryserTree (x ++ y) (reflectedRows ps) := by
  rw [ryserTree_reflected ps x y sizes]
  simp [evaluateReflected, reflectedFactored_correct, choiceSum]


def signedLeaf {α β : Type} (f : α → ℤ) (g : β → ℤ) (x : α) (y : β)
    (E : List (List (α → α))) (O : List (List (β → β))) : ℤ :=
  choiceSum f x E * choiceSum g y O

/-- Choose the parity branch for each pair and record its sign and operations. -/
def factoredLeaves {α β : Type} : List (ReflectedChoice α β) →
    List (List (α → α)) → List (List (β → β)) →
    List (ℤ × List (List (α → α)) × List (List (β → β)))
  | [], E, O => [(1,E,O)]
  | p :: ps, E, O =>
    factoredLeaves ps (E ++ [[id, p.two]]) O ++
      (factoredLeaves ps (E ++ [[p.one]]) (O ++ [[p.left, p.right]])).map
        (fun q => (-q.1, q.2))

private theorem sum_neg_product {α β : Type} (f : α → ℤ) (g : β → ℤ) (x : α) (y : β)
    (ls : List (ℤ × List (List (α → α)) × List (List (β → β)))) :
    (ls.map fun q => -q.1 * signedLeaf f g x y q.2.1 q.2.2).sum =
      -(ls.map fun q => q.1 * signedLeaf f g x y q.2.1 q.2.2).sum := by
  induction ls with
  | nil => simp
  | cons a as ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, neg_mul, neg_add]

theorem reflectedFactored_leaves {α β : Type} (f : α → ℤ) (g : β → ℤ) (x : α) (y : β)
    (ps : List (ReflectedChoice α β)) (E : List (List (α → α))) (O : List (List (β → β))) :
    reflectedFactored f g x y ps E O =
      ((factoredLeaves ps E O).map fun q => q.1 * signedLeaf f g x y q.2.1 q.2.2).sum := by
  induction ps generalizing E O with
  | nil => simp [reflectedFactored, factoredLeaves, signedLeaf]
  | cons a as ih =>
    simp only [reflectedFactored, factoredLeaves, ih, List.map_append, List.sum_append, List.map_map,
      Function.comp_def]
    rw [sum_neg_product f g x y, sub_eq_add_neg]
