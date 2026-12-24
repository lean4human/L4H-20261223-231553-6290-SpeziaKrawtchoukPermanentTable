import Target
import Mathlib
open Finset
namespace SP
def sign (b : Bool) : ℤ := if b then -1 else 1

variable {n : ℕ}
def weight (v : Fin n → Bool) := ∏ i, sign (v i)

theorem orth (f : Fin n → Fin n) :
    (∑ v : Fin n → Bool, weight v * ∏ i, sign (v (f i))) =
      if Function.Bijective f then (2:ℤ)^n else 0 := by
  classical
  by_cases h : Function.Bijective f
  · rw [ite_eq_left h]
    suffices ∀ v : Fin n → Bool, weight v * (∏ i, sign (v (f i))) = 1 by simp [this]
    intro v
    unfold weight
    rw [← (Equiv.ofBijective f h).prod_comp (fun i => sign (v i)), ← prod_mul_distrib]
    apply prod_eq_one
    intro j _
    change sign (v (f j)) * sign (v (f j)) = 1
    cases v (f j) <;> decide
  · rw [ite_eq_right h]
    have hn := mt (Finite.surjective_iff_bijective (f := f)).mp h
    unfold Function.Surjective at hn
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    let E := (Equiv.piSplitAt i (fun _ => Bool)).symm
    rw [← E.sum_comp, Fintype.sum_prod_type, sum_comm]
    apply sum_eq_zero
    intro u _
    have off (j : Fin n) (hj : j ≠ i) : E (true,u) j = E (false,u) j := by
      simp [E,Equiv.piSplitAt_symm_apply,hj]
    have a : (∏ j ∈ univ.erase i, sign (E (true,u) j)) =
        ∏ j ∈ univ.erase i, sign (E (false,u) j) := by
      exact prod_congr rfl fun j hj => congrArg sign (off j (mem_erase.mp hj).1)
    have b (j : Fin n) := off (f j) (hi j)
    rw [Fintype.sum_bool]
    unfold weight
    rw [← mul_prod_erase _ _ (mem_univ i),
        ← mul_prod_erase _ (fun j => sign (E (false,u) j)) (mem_univ i),a]
    simp only [b]
    simp [E,Equiv.piSplitAt_symm_apply,sign]

theorem glynn (M : Matrix (Fin n) (Fin n) ℤ) :
    (∑ v : Fin n → Bool, weight v * ∏ j, ∑ i, sign (v i) * M i j) =
    2^n * M.permanent := by
  classical
  simp_rw [Fintype.prod_sum,prod_mul_distrib,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul,orth,ite_mul,zero_mul,← Finset.sum_filter,← Finset.mul_sum]
  congr 1
  rw [Finset.sum_subtype _ (p := Function.Bijective) (fun f => by simp)]
  exact Equiv.bijectiveEquiv.sum_comp (fun e : Equiv.Perm (Fin n) => ∏ i, M (e i) i)
end SP
