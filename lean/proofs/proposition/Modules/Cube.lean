import Sign
open Finset
namespace SP

def combine (a b : List ℤ) := a.zipWith (· + ·) b
def minus (a b : List ℤ) := a.zipWith (· - ·) b

def cube : List (List ℤ) → List ℤ → ℤ
  | [], x => x.prod
  | a::l, x => cube l (combine x a) - cube l (minus x a)

theorem zip {n : ℕ} (x a : Fin n → ℤ) (op : ℤ → ℤ → ℤ) :
    List.zipWith op (List.ofFn x) (List.ofFn a) = List.ofFn (fun j => op (x j) (a j)) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.ofFn_succ,ih]

def cons {n : ℕ} (b : Bool) (v : Fin n → Bool) : Fin (n+1) → Bool :=
  Fin.cons (α := fun _ => Bool) b v

theorem splitSum {n : ℕ} (f : (Fin (n+1) → Bool) → ℤ) :
    ∑ v, f v = (∑ v, f (cons true v)) + ∑ v, f (cons false v) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp,Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

theorem spec {n m : ℕ} (A : Fin n → Fin m → ℤ) (x : Fin m → ℤ) :
    cube (List.ofFn fun i => List.ofFn (A i)) (List.ofFn x) =
    ∑ v : Fin n → Bool, weight v * ∏ j, (x j + ∑ i, sign (v i)*A i j) := by
  induction n generalizing x with
  | zero => simp [cube,List.prod_ofFn,weight]
  | succ n ih =>
    rw [List.ofFn_succ,cube,combine,minus,zip,zip,
      ih (fun i => A i.succ), ih (fun i => A i.succ),
      splitSum]
    rw [sub_eq_add_neg,add_comm,← sum_neg_distrib]
    congr 1
    · apply sum_congr rfl
      intro v _
      have w : weight (cons true v) = -weight v := by
        unfold weight
        rw [Fin.prod_univ_succ]
        simp [cons,sign]
      rw [w,neg_mul]
      congr 2
      apply prod_congr rfl
      intro j _
      rw [Fin.sum_univ_succ]
      simp [cons,sign,sub_eq_add_neg,add_assoc]
    · apply sum_congr rfl
      intro v _
      have w : weight (cons false v) = weight v := by
        unfold weight
        rw [Fin.prod_univ_succ]
        simp [cons,sign]
      rw [w]
      congr 1
      apply prod_congr rfl
      intro j _
      rw [Fin.sum_univ_succ]
      simp [cons,sign,add_assoc]

theorem eval {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    cube (List.ofFn fun i => List.ofFn (M i)) (List.ofFn fun _ : Fin n => (0:ℤ)) =
      2^n*M.permanent := by
  rw [spec (n := n) (m := n) (fun i j => M i j) (fun _ => 0),← glynn]
  simp
end SP
