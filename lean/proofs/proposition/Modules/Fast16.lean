import Chunk16x0
import Fold
open SP
open Packed
def a16 : List ℤ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def b16 : List ℤ := [15, 13, 11, 9, 7, 5, 3, 1, -1, -3, -5, -7, -9, -11, -13, -15]
def l16 : List (List ℤ) := [[105, 77, 53, 33, 17, 5, -3, -7, -7, -3, 5, 17, 33, 53, 77, 105], [455, 273, 143, 57, 7, -15, -17, -7, 7, 17, 15, -7, -57, -143, -273, -455], [1365, 637, 221, 21, -43, -35, -3, 21, 21, -3, -35, -43, 21, 221, 637, 1365], [3003, 1001, 143, -99, -77, 1, 39, 21, -21, -39, -1, 77, 99, -143, -1001, -3003], [5005, 1001, -143, -187, -11, 65, 25, -35, -35, 25, 65, -11, -187, -143, 1001, 5005], [6435, 429, -429, -99, 99, 45, -45, -35, 35, 45, -45, -99, 99, 429, -429, -6435], [6435, -429, -429, 99, 99, -45, -45, 35, 35, -45, -45, 99, 99, -429, -429, 6435], [5005, -1001, -143, 187, -11, -65, 25, 35, -35, -25, 65, 11, -187, 143, 1001, -5005], [3003, -1001, 143, 99, -77, -1, 39, -21, -21, 39, -1, -77, 99, 143, -1001, 3003], [1365, -637, 221, -21, -43, 35, -3, -21, 21, 3, -35, 43, 21, -221, 637, -1365], [455, -273, 143, -57, 7, 15, -17, 7, 7, -17, 15, 7, -57, 143, -273, 455], [105, -77, 53, -33, 17, -5, -3, 7, -7, 3, 5, -17, 33, -53, 77, -105], [15, -13, 11, -9, 7, -5, 3, -1, -1, 3, -5, 7, -9, 11, -13, 15], [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1]]
theorem calc16 : cube l16 (combine a16 b16) = 4580143001996627592582221432937775104 := by
  have h := Packed.spec 16 262144 65536 l16 (SP.combine a16 b16) (by decide) (by decide) (by decide) (by decide +kernel)
  have e : l16.map (encode 262144 0) = tail16_2 := by decide +kernel
  have g : encode 262144 (65536:ℕ) (SP.combine a16 b16) = 124304723375548193243762761548619297054282903128177255295359599235885193370749864837136 := by decide +kernel
  rw [e,g,node16_2_0] at h
  exact h.symm
theorem eq16 : (speziaMatrix 16).permanent = 279549743774208227086317226131456 := by
  have h := SP.eval (speziaMatrix 16)
  have e : List.ofFn (fun i => List.ofFn (speziaMatrix 16 i)) = a16::b16::l16 := by decide +kernel
  have z : List.ofFn (fun _ : Fin 16 => (0:ℤ)) = List.replicate a16.length 0 := by decide
  have s : ∀ x ∈ l16, x.length = a16.length := by decide +kernel
  have t : alternating false l16 := by simp only [l16,alternating,revOK]; decide +kernel
  rw [e,z,quarter _ _ _ (by decide) (by decide) s (by decide) (by decide) t (by decide),calc16] at h
  norm_num at h
  omega
