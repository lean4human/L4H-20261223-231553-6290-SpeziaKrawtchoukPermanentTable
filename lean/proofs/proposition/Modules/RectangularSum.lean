import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

structure ReflectedChoice (α β : Type) where
  two : α → α
  one : α → α
  left : β → β
  right : β → β

def choiceSum {α : Type} (f : α → ℤ) (v : α) : List (List (α → α)) → ℤ
  | [] => f v
  | updates :: rest => (updates.map fun u => choiceSum f (u v) rest).sum

theorem choiceSum_append {α : Type} (f : α → ℤ) (v : α)
    (prefixOps suffixOps : List (List (α → α))) :
    choiceSum f v (prefixOps ++ suffixOps) =
      choiceSum (fun x => choiceSum f x suffixOps) v prefixOps := by
  induction prefixOps generalizing v with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append, choiceSum, ih]

private theorem listSum_add {α : Type} (xs : List α) (f g : α → ℤ) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private theorem listSum_mul {α : Type} (xs : List α) (f : α → ℤ) (c : ℤ) :
    (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

theorem choiceSum_add {α : Type} (f g : α → ℤ) (v : α) (ops : List (List (α → α))) :
    choiceSum (fun x => f x + g x) v ops = choiceSum f v ops + choiceSum g v ops := by
  induction ops generalizing v with
  | nil => rfl
  | cons a as ih => simp only [choiceSum, ih, listSum_add]

theorem choiceSum_mul {α : Type} (f : α → ℤ) (c : ℤ) (v : α) (ops : List (List (α → α))) :
    choiceSum (fun x => c * f x) v ops = c * choiceSum f v ops := by
  induction ops generalizing v with
  | nil => rfl
  | cons a as ih => simp only [choiceSum, ih, listSum_mul]

theorem choiceSum_sub {α : Type} (f g : α → ℤ) (v : α) (ops : List (List (α → α))) :
    choiceSum (fun x => f x - g x) v ops = choiceSum f v ops - choiceSum g v ops := by
  simp only [sub_eq_add_neg, choiceSum_add]
  have h := choiceSum_mul g (-1) v ops
  simp only [neg_one_mul] at h
  rw [h]

def reflectedDirect {α β : Type} (f : α → ℤ) (g : β → ℤ) :
    List (ReflectedChoice α β) → α → β → ℤ
  | [], x, y => f x * g y
  | p :: ps, x, y =>
      (reflectedDirect f g ps x y + reflectedDirect f g ps (p.two x) y) -
        (reflectedDirect f g ps (p.one x) (p.left y) +
          reflectedDirect f g ps (p.one x) (p.right y))

def reflectedFactored {α β : Type} (f : α → ℤ) (g : β → ℤ) (x : α) (y : β) :
    List (ReflectedChoice α β) → List (List (α → α)) → List (List (β → β)) → ℤ
  | [], E, O => choiceSum f x E * choiceSum g y O
  | p :: ps, E, O =>
      reflectedFactored f g x y ps (E ++ [[id, p.two]]) O -
        reflectedFactored f g x y ps (E ++ [[p.one]]) (O ++ [[p.left, p.right]])

theorem reflectedFactored_correct {α β : Type} (f : α → ℤ) (g : β → ℤ) (x : α) (y : β)
    (ps : List (ReflectedChoice α β)) (E : List (List (α → α))) (O : List (List (β → β))) :
    reflectedFactored f g x y ps E O =
      choiceSum (fun a => choiceSum (reflectedDirect f g ps a) y O) x E := by
  induction ps generalizing E O with
  | nil =>
    simp only [reflectedDirect, reflectedFactored, choiceSum_mul]
    simpa only [mul_comm] using
      (choiceSum_mul f (choiceSum g y O) x E).symm
  | cons p ps ih =>
    simp only [reflectedFactored, ih, choiceSum_append, reflectedDirect, choiceSum_add,
      choiceSum_sub, choiceSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, id_eq]
