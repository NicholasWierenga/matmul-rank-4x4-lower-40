module

public import MMRank.NonsingularBilinear
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Up to the first three coefficients of a vanishing wedge on an affine
line. No derivative or division by an integer is used. -/
namespace DefectRatio
open Polynomial Module
noncomputable section

variable {K : Type*} [Field K] [Infinite K]

theorem cubic_zero (a b c d : K)
    (away : Set.Finite {t : K | a+t*(b+t*(c+t*d)) ≠ 0}) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  let p : K[X] := C a+X*(C b+X*(C c+X*C d))
  have hp : p = 0 := by
    by_contra hn
    obtain ⟨t,ht⟩ := (away.union (finite_setOfPred_isRoot hn)).exists_notMem
    apply ht
    by_cases h : a+t*(b+t*(c+t*d)) = 0
    · exact Or.inr (show p.eval t = 0 from by simpa [p, mul_comm t d] using h)
    exact Or.inl h
  have z (n : ℕ) : p.coeff n = 0 := by rw [hp,coeff_zero]
  have c0 (q : K[X]) : (X*q).coeff 0 = 0 := by simp
  refine ⟨?_,?_,?_⟩
  · simpa [p] using z 0
  · simpa only [p,coeff_add,coeff_C_succ,coeff_X_mul,zero_add,c0,add_zero,
      coeff_C_zero] using z (0+1)
  · simpa only [p,coeff_add,coeff_C_succ,coeff_X_mul,zero_add,c0,add_zero,
      coeff_C_zero] using z ((0+1)+1)

theorem wedge_coeff (b c d e f g h i : K)
    (away : Set.Finite {t : K |
      (1+t*(b+t*c))*(t*(d+t*e)) ≠ (t*(f+t*g))*(t*(h+t*i))}) :
    d = 0 ∧ e = f*h ∧ b*e = f*i+g*h := by
  have zero := cubic_zero d (b*d+e-f*h) (c*d+b*e-f*i-g*h) (c*e-g*i) (by
    apply (away.insert 0).subset
    intro t ht
    by_cases tn : t = 0
    · exact Or.inl tn
    right
    intro eq
    apply ht
    apply (mul_eq_zero.mp (show t*(d+t*(b*d+e-f*h+t*(c*d+b*e-f*i-g*h+t*(c*e-g*i)))) = 0 from
      by linear_combination eq)).resolve_left tn)
  obtain ⟨rfl,h₁,h₂⟩ := zero
  rw [mul_zero,zero_add] at h₁ h₂
  exact ⟨rfl,sub_eq_zero.mp h₁,by linear_combination h₂⟩

end
end DefectRatio
#print axioms DefectRatio.wedge_coeff
