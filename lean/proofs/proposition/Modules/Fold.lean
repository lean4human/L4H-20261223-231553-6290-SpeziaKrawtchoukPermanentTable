import Cube
open SP
namespace SP

def revOK (b : Bool) (a : List ℤ) :=
  if b then a.reverse = a.map Neg.neg else a.reverse = a

def alternating : Bool → List (List ℤ) → Prop
  | _, [] => True
  | b, a::l => revOK b a ∧ alternating (!b) l

theorem reflection (l : List (List ℤ)) (x : List ℤ) (b : Bool) (h : alternating b l)
    (hs : ∀ a ∈ l, a.length = x.length) :
    cube l x.reverse = (-1:ℤ)^((l.length + b.toNat)/2) * cube l x := by
  induction l generalizing b x with
  | nil => simp [cube,List.prod_reverse]; cases b <;> simp
  | cons a l ih =>
    have e := hs a (by simp)
    have t : ∀ a ∈ l, a.length = x.length := fun y hy => hs y (by simp [hy])
    rw [alternating] at h
    have add : (combine x a).reverse = combine x.reverse a.reverse := by
      exact List.reverse_zipWith (by omega)
    have sub : (minus x a).reverse = minus x.reverse a.reverse := by
      exact List.reverse_zipWith (by omega)
    have i := ih (combine x a) (!b) h.2 (by simp [combine,e]; exact t)
    have j := ih (minus x a) (!b) h.2 (by simp [minus,e]; exact t)
    rw [cube,cube,List.length_cons]
    cases b with
    | false =>
      have v : a.reverse = a := h.1
      rw [v] at add sub
      rw [← add,← sub,i,j,mul_sub]
      simp
    | true =>
      have v : a.reverse = a.map Neg.neg := h.1
      rw [v] at add sub
      have m : combine x.reverse (a.map Neg.neg) = minus x.reverse a := by
        simp [combine,minus,List.zipWith_map_right,sub_eq_add_neg]
      have p : minus x.reverse (a.map Neg.neg) = combine x.reverse a := by
        simp [combine,minus,List.zipWith_map_right]
      rw [m] at add
      rw [p] at sub
      rw [← add,← sub,i,j]
      simp only [Bool.toNat_false,Bool.toNat_true,Bool.not_true,Nat.add_zero,
        show (l.length+1+1)/2 = l.length/2+1 by omega,pow_succ]
      ring

theorem negate (l : List (List ℤ)) (x : List ℤ)
    (hs : ∀ a ∈ l, a.length = x.length) :
    cube l (x.map Neg.neg) = (-1:ℤ)^(l.length+x.length) * cube l x := by
  induction l generalizing x with
  | nil => simp [cube,List.prod_map_neg]
  | cons a l ih =>
    have e := hs a (by simp)
    have t : ∀ a ∈ l, a.length = x.length := fun y hy => hs y (by simp [hy])
    have i := ih (combine x a) (by simp [combine,e]; exact t)
    have j := ih (minus x a) (by simp [minus,e]; exact t)
    have m : combine (x.map Neg.neg) a = (minus x a).map Neg.neg := by
      simp [combine,minus,List.zipWith_map_left,List.map_zipWith,sub_eq_add_neg,add_comm]
    have p : minus (x.map Neg.neg) a = (combine x a).map Neg.neg := by
      simp [combine,minus,List.zipWith_map_left,List.map_zipWith,sub_eq_add_neg,add_comm]
    rw [cube,cube,m,p,i,j,List.length_cons]
    simp only [show (combine x a).length = x.length by simp [combine,e],
      show (minus x a).length = x.length by simp [minus,e],
      show l.length+1+x.length = l.length+x.length+1 by omega,pow_succ]
    ring

theorem quarter (a b : List ℤ) (l : List (List ℤ))
    (ha : a.length = l.length + 2) (hb : b.length = a.length)
    (hs : ∀ z ∈ l, z.length = a.length)
    (ea : a.reverse = a) (eb : b.reverse = b.map Neg.neg)
    (alt : alternating false l) (od : l.length/2 % 2 = 1) :
    cube (a::b::l) (List.replicate a.length 0) = 4 * cube l (combine a b) := by
  have ad (w : List ℤ) : combine (List.replicate w.length 0) w = w := by
    induction w <;> simp_all only [combine,List.length_cons,List.replicate_succ,
      List.zipWith_cons_cons,zero_add,List.length_nil,List.replicate_zero,List.zipWith_nil_left]
  have su (w : List ℤ) : minus (List.replicate w.length 0) w = w.map Neg.neg := by
    induction w <;> simp_all only [minus,List.length_cons,List.replicate_succ,
      List.zipWith_cons_cons,zero_sub,List.length_nil,List.replicate_zero,List.zipWith_nil_left,
      List.map_cons,List.map_nil]
  have ng := negate (b::l) a (by simpa using And.intro hb hs)
  have ref := reflection l (combine a b) false alt (by simp [combine,hb]; exact hs)
  have rev : (combine a b).reverse = minus a b := by
    unfold combine
    rw [List.reverse_zipWith hb.symm,ea,eb]
    simp [minus,List.zipWith_map_right,sub_eq_add_neg]
  have e : (-1:ℤ) ^ ((b::l).length+a.length) = -1 :=
    Odd.neg_one_pow (by rw [List.length_cons,ha]; exact ⟨l.length+1,by omega⟩)
  have f : (-1:ℤ) ^ ((l.length+false.toNat)/2) = -1 := by
    apply Odd.neg_one_pow
    simp only [Bool.toNat_false,Nat.add_zero]
    exact Nat.odd_iff.mpr od
  rw [e] at ng
  rw [rev,f] at ref
  rw [cube,ad,su,ng,cube,ref]
  ring
end SP
