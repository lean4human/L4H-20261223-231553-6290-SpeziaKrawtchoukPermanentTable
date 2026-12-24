import Cube
namespace Packed
open SP

def unpack : ℕ → ℕ → ℕ → ℕ → ℤ
 | 0, _, _, _ => 1
 | n+1, b, c, x => ((x % b : ℕ) - (c:ℤ)) * unpack n b c (x/b)

def encode (b : ℕ) (c : ℤ) : List ℤ → ℤ
 | [] => 0
 | y::ys => y+c + (b:ℤ)*encode b c ys

def fits (b : ℕ) (c : ℤ) (l : List ℤ) := ∀ x ∈ l, 0 ≤ x+c ∧ x+c < b

theorem valid {b c : ℕ} {l : List ℤ} (h : fits b c l) :
    0 ≤ encode b c l ∧ unpack l.length b c (encode b c l).toNat = l.prod := by
  induction l with
  | nil => simp [encode,unpack]
  | cons y l ih =>
    obtain ⟨lo,hi⟩ := h y (by simp)
    obtain ⟨nonneg,eq⟩ := ih (fun x hx => h x (by simp [hx]))
    have cast : (encode b c (y::l)).toNat = (y+c).toNat + b*(encode b c l).toNat := by
      rw [encode,Int.toNat_add lo (by positivity),Int.toNat_mul (by positivity) nonneg,Int.toNat_natCast]
    constructor
    · rw [encode]; positivity
    · rw [List.length_cons,unpack,cast,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega),
        Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega),zero_add,eq,
        Int.toNat_of_nonneg lo,List.prod_cons]
      congr 1
      omega

theorem linear (b : ℕ) (c d : ℤ) (l x : List ℤ) (h : x.length = l.length) :
    encode b (c+d) (combine x l) = encode b c x + encode b d l ∧
    encode b (c-d) (minus x l) = encode b c x - encode b d l := by
  induction x generalizing l with
  | nil => cases l <;> simp_all [combine,minus,encode]
  | cons y x ih =>
    cases l with
    | nil => simp at h
    | cons z l =>
      obtain ⟨e,f⟩ := ih l (by simpa using h)
      change encode b _ ((y+z)::combine x l) = _ ∧ encode b _ ((y-z)::minus x l) = _
      simp only [encode,e,f]
      constructor <;> ring

def fast (n b c : ℕ) : List ℤ → ℤ → ℤ
  | [], x => unpack n b c x.toNat
  | a::l, x => fast n b c l (x+a) - fast n b c l (x-a)

def radius (x : List ℤ) := x.foldr (fun y t => max y.natAbs t) 0

theorem rad (x : List ℤ) (y : ℤ) (hy : y ∈ x) : y.natAbs ≤ radius x := by
  induction x with
  | nil => simp at hy
  | cons z l ih =>
    change _ ≤ max z.natAbs (radius l)
    rcases List.mem_cons.mp hy with rfl|e
    · exact le_max_left _ _
    · exact (ih e).trans (le_max_right _ _)

theorem radiusBound (x a : List ℤ) :
    radius (combine x a) ≤ radius x + radius a ∧ radius (minus x a) ≤ radius x + radius a := by
  induction x generalizing a with
  | nil => simp [radius,combine,minus]
  | cons y x ih =>
    cases a with
    | nil => simp [radius,combine,minus]
    | cons z a =>
      have e := ih a
      simp only [radius,combine,minus,List.zipWith_cons_cons,List.foldr_cons] at e ⊢
      omega

theorem spec (n b c : ℕ) (l : List (List ℤ)) (x : List ℤ)
    (hc : 2*c < b) (hl : ∀ a ∈ l, a.length = n) (hx : x.length = n)
    (h : radius x + (l.map radius).sum ≤ c) :
    fast n b c (l.map (encode b 0)) (encode b c x) = cube l x := by
  induction l generalizing x with
  | nil =>
    have f : fits b c x := by
      intro y hy
      have := rad x y hy
      omega
    subst n
    exact (valid f).2
  | cons a l ih =>
    have e := hl a (by simp)
    have t : ∀ y ∈ l, y.length = n := fun y hy => hl y (by simp [hy])
    have lin := linear b c 0 a x (hx.trans e.symm)
    simp only [add_zero,sub_zero] at lin
    have u := radiusBound x a
    simp only [List.map_cons,List.sum_cons] at h
    rw [List.map_cons,fast,← lin.1,← lin.2,cube,ih _ t (by simp [combine,hx,e]) (by omega),
      ih _ t (by simp [minus,hx,e]) (by omega)]
end Packed
