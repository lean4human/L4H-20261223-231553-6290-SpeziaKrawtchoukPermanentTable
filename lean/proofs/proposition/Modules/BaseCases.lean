import Fold
open SP
def a4 : List ℤ := [1, 1, 1, 1]
def b4 : List ℤ := [3, 1, -1, -3]
def l4 : List (List ℤ) := [[3, -1, -1, 3], [1, -1, 1, -1]]
theorem calc4 : cube l4 (combine a4 b4) = 96 := by decide +kernel
theorem eq4 : (speziaMatrix 4).permanent = 24 := by
  have h := SP.eval (speziaMatrix 4)
  have e : List.ofFn (fun i => List.ofFn (speziaMatrix 4 i)) = a4::b4::l4 := by decide +kernel
  have z : List.ofFn (fun _ : Fin 4 => (0:ℤ)) = List.replicate a4.length 0 := by decide
  have s : ∀ x ∈ l4, x.length = a4.length := by decide +kernel
  have t : alternating false l4 := by simp only [l4,alternating,revOK]; decide +kernel
  rw [e,z,quarter _ _ _ (by decide) (by decide) s (by decide) (by decide) t (by decide),calc4] at h
  norm_num at h
  omega
def a5 : List ℤ := [1, 1, 1, 1, 1]
def b5 : List ℤ := [4, 2, 0, -2, -4]
def l5 : List (List ℤ) := [[6, 0, -2, 0, 6], [4, -2, 0, 2, -4], [1, -1, 1, -1, 1]]
theorem calc5 : cube l5 (combine a5 b5) = 256 := by decide +kernel
theorem eq5 : (speziaMatrix 5).permanent = 32 := by
  have h := SP.eval (speziaMatrix 5)
  have e : List.ofFn (fun i => List.ofFn (speziaMatrix 5 i)) = a5::b5::l5 := by decide +kernel
  have z : List.ofFn (fun _ : Fin 5 => (0:ℤ)) = List.replicate a5.length 0 := by decide
  have s : ∀ x ∈ l5, x.length = a5.length := by decide +kernel
  have t : alternating false l5 := by simp only [l5,alternating,revOK]; decide +kernel
  rw [e,z,quarter _ _ _ (by decide) (by decide) s (by decide) (by decide) t (by decide),calc5] at h
  norm_num at h
  omega
def a8 : List ℤ := [1, 1, 1, 1, 1, 1, 1, 1]
def b8 : List ℤ := [7, 5, 3, 1, -1, -3, -5, -7]
def l8 : List (List ℤ) := [[21, 9, 1, -3, -3, 1, 9, 21], [35, 5, -5, -3, 3, 5, -5, -35], [35, -5, -5, 3, 3, -5, -5, 35], [21, -9, 1, 3, -3, -1, 9, -21], [7, -5, 3, -1, -1, 3, -5, 7], [1, -1, 1, -1, 1, -1, 1, -1]]
theorem calc8 : cube l8 (combine a8 b8) = -568565760 := by decide +kernel
theorem eq8 : (speziaMatrix 8).permanent = -8883840 := by
  have h := SP.eval (speziaMatrix 8)
  have e : List.ofFn (fun i => List.ofFn (speziaMatrix 8 i)) = a8::b8::l8 := by decide +kernel
  have z : List.ofFn (fun _ : Fin 8 => (0:ℤ)) = List.replicate a8.length 0 := by decide
  have s : ∀ x ∈ l8, x.length = a8.length := by decide +kernel
  have t : alternating false l8 := by simp only [l8,alternating,revOK]; decide +kernel
  rw [e,z,quarter _ _ _ (by decide) (by decide) s (by decide) (by decide) t (by decide),calc8] at h
  norm_num at h
  omega
def a9 : List ℤ := [1, 1, 1, 1, 1, 1, 1, 1, 1]
def b9 : List ℤ := [8, 6, 4, 2, 0, -2, -4, -6, -8]
def l9 : List (List ℤ) := [[28, 14, 4, -2, -4, -2, 4, 14, 28], [56, 14, -4, -6, 0, 6, 4, -14, -56], [70, 0, -10, 0, 6, 0, -10, 0, 70], [56, -14, -4, 6, 0, -6, 4, 14, -56], [28, -14, 4, 2, -4, 2, 4, -14, 28], [8, -6, 4, -2, 0, 2, -4, 6, -8], [1, -1, 1, -1, 1, -1, 1, -1, 1]]
theorem calc9 : cube l9 (combine a9 b9) = -32086425600 := by decide +kernel
theorem eq9 : (speziaMatrix 9).permanent = -250675200 := by
  have h := SP.eval (speziaMatrix 9)
  have e : List.ofFn (fun i => List.ofFn (speziaMatrix 9 i)) = a9::b9::l9 := by decide +kernel
  have z : List.ofFn (fun _ : Fin 9 => (0:ℤ)) = List.replicate a9.length 0 := by decide
  have s : ∀ x ∈ l9, x.length = a9.length := by decide +kernel
  have t : alternating false l9 := by simp only [l9,alternating,revOK]; decide +kernel
  rw [e,z,quarter _ _ _ (by decide) (by decide) s (by decide) (by decide) t (by decide),calc9] at h
  norm_num at h
  omega
def a12 : List ℤ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def b12 : List ℤ := [11, 9, 7, 5, 3, 1, -1, -3, -5, -7, -9, -11]
def l12 : List (List ℤ) := [[55, 35, 19, 7, -1, -5, -5, -1, 7, 19, 35, 55], [165, 75, 21, -5, -11, -5, 5, 11, 5, -21, -75, -165], [330, 90, -6, -22, -6, 10, 10, -6, -22, -6, 90, 330], [462, 42, -42, -14, 14, 10, -10, -14, 14, 42, -42, -462], [462, -42, -42, 14, 14, -10, -10, 14, 14, -42, -42, 462], [330, -90, -6, 22, -6, -10, 10, 6, -22, 6, 90, -330], [165, -75, 21, 5, -11, 5, 5, -11, 5, 21, -75, 165], [55, -35, 19, -7, -1, 5, -5, 1, 7, -19, 35, -55], [11, -9, 7, -5, 3, -1, -1, 3, -5, 7, -9, 11], [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1]]
theorem calc12 : cube l12 (combine a12 b12) = -14954522342074613760 := by decide +kernel
theorem eq12 : (speziaMatrix 12).permanent = -14604025724682240 := by
  have h := SP.eval (speziaMatrix 12)
  have e : List.ofFn (fun i => List.ofFn (speziaMatrix 12 i)) = a12::b12::l12 := by decide +kernel
  have z : List.ofFn (fun _ : Fin 12 => (0:ℤ)) = List.replicate a12.length 0 := by decide
  have s : ∀ x ∈ l12, x.length = a12.length := by decide +kernel
  have t : alternating false l12 := by simp only [l12,alternating,revOK]; decide +kernel
  rw [e,z,quarter _ _ _ (by decide) (by decide) s (by decide) (by decide) t (by decide),calc12] at h
  norm_num at h
  omega
