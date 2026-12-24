import Chunk13x0
import Fold
open SP
open Packed
def a13 : List ℤ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def b13 : List ℤ := [12, 10, 8, 6, 4, 2, 0, -2, -4, -6, -8, -10, -12]
def l13 : List (List ℤ) := [[66, 44, 26, 12, 2, -4, -6, -4, 2, 12, 26, 44, 66], [220, 110, 40, 2, -12, -10, 0, 10, 12, -2, -40, -110, -220], [495, 165, 15, -27, -17, 5, 15, 5, -17, -27, 15, 165, 495], [792, 132, -48, -36, 8, 20, 0, -20, -8, 36, 48, -132, -792], [924, 0, -84, 0, 28, 0, -20, 0, 28, 0, -84, 0, 924], [792, -132, -48, 36, 8, -20, 0, 20, -8, -36, 48, 132, -792], [495, -165, 15, 27, -17, -5, 15, -5, -17, 27, 15, -165, 495], [220, -110, 40, -2, -12, 10, 0, -10, 12, 2, -40, 110, -220], [66, -44, 26, -12, 2, 4, -6, 4, 2, -12, 26, -44, 66], [12, -10, 8, -6, 4, -2, 0, 2, -4, 6, -8, 10, -12], [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1]]
theorem calc13 : cube l13 (combine a13 b13) = 599488278171852671549440 := by
  have h := Packed.spec 13 32768 8192 l13 (SP.combine a13 b13) (by decide) (by decide) (by decide) (by decide +kernel)
  have e : l13.map (encode 32768 0) = tail13_2 := by decide +kernel
  have g : encode 32768 (8192:ℕ) (SP.combine a13 b13) = 12537728734478960640970309794303509255604715796631394820109 := by decide +kernel
  rw [e,g,node13_2_0] at h
  exact h.symm
theorem eq13 : (speziaMatrix 13).permanent = 292718885826099937280 := by
  have h := SP.eval (speziaMatrix 13)
  have e : List.ofFn (fun i => List.ofFn (speziaMatrix 13 i)) = a13::b13::l13 := by decide +kernel
  have z : List.ofFn (fun _ : Fin 13 => (0:ℤ)) = List.replicate a13.length 0 := by decide
  have s : ∀ x ∈ l13, x.length = a13.length := by decide +kernel
  have t : alternating false l13 := by simp only [l13,alternating,revOK]; decide +kernel
  rw [e,z,quarter _ _ _ (by decide) (by decide) s (by decide) (by decide) t (by decide),calc13] at h
  norm_num at h
  omega
