import Fold
open SP

theorem zeroByReflection {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (l : List (List ℤ))
    (h : List.ofFn (fun i => List.ofFn (M i)) = l)
    (hs : ∀ a ∈ l, a.length = n) (a : alternating false l) (od : l.length/2%2=1) :
    M.permanent = 0 := by
  have g := SP.eval M
  rw [h] at g
  let z := List.ofFn (fun _ : Fin n => (0:ℤ))
  have f : (-1:ℤ)^((l.length+false.toNat)/2) = -1 :=
    Odd.neg_one_pow (by simpa only [Bool.toNat_false,Nat.add_zero,Nat.odd_iff] using od)
  have e := reflection l z false a (by simpa [z] using hs)
  have eq : z.reverse = z := by simp [z,List.ofFn_const]
  rw [eq,f] at e
  have : cube l z = 0 := by omega
  exact (mul_eq_zero.mp (g.symm.trans this)).resolve_left (by positivity)
