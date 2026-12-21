module

public import MixedConic

@[expose] public section

/-! A quadratic equation with nonzero mixed coefficients becomes
the standard conic by an explicit linear change in any characteristic. -/
namespace Rank39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

open Polynomial

def meetAll (u : I → Three K) : Prop :=
  ∀ a b : Three K, a ≠ 0 → b ≠ 0 → ∃ i, a ⬝ᵥ u i ≠ 0 ∧ b ⬝ᵥ u i ≠ 0

omit [Fintype I] in
theorem meet_change (u : I → Three K) (e : Three K ≃ₗ[K] Three K) (meet : meetAll u) :
    meetAll (fun i => e (u i)) := by
  let pull (a : Three K) := (dotProductEquiv K (Fin 3)).symm
    ((dotProductBilin K K a).comp e.toLinearMap)
  have he (a y : Three K) : pull a ⬝ᵥ y = a ⬝ᵥ e y :=
    DFunLike.congr_fun ((dotProductEquiv K (Fin 3)).apply_symm_apply
      ((dotProductBilin K K a).comp e.toLinearMap)) y
  have nz (a : Three K) (ha : a ≠ 0) : pull a ≠ 0 := by
    intro h
    apply ha
    funext i
    have eq := he a (e.symm (Pi.single i 1))
    rw [h,zero_dotProduct,LinearEquiv.apply_symm_apply,dotProduct_single,mul_one] at eq
    exact eq.symm
  intro a b ha hb
  obtain ⟨i,hi,hj⟩ := meet _ _ (nz a ha) (nz b hb)
  exact ⟨i,by rwa [← he],by rwa [← he]⟩

omit [Fintype I] in
theorem coefficients_nonzero (u : I → Three K) (meet : meetAll u)
    (a : Three K) (ha : a ≠ 0) (h : ∀ i, a ⬝ᵥ mixed (u i) = 0) :
    a 0 ≠ 0 ∧ a 1 ≠ 0 ∧ a 2 ≠ 0 := by
  have kill (j : Fin 3) (b : Three K) (hz : ∀ i, u i j * (b ⬝ᵥ u i) = 0) : b = 0 := by
    by_contra hn
    obtain ⟨i,hi,hj⟩ := meet (Pi.single j 1) b (by simp) hn
    rw [single_dotProduct,one_mul] at hi
    exact mul_ne_zero hi hj (hz i)
  simp [mixed,dotProduct,Fin.sum_univ_three] at h
  refine ⟨?_,?_,?_⟩
  · intro h0
    have e := kill 2 ![a 1,a 2,0] (by
      intro i
      have z := h i
      rw [h0,zero_mul,zero_add] at z
      simp [dotProduct,Fin.sum_univ_three]
      apply mul_eq_zero.mp
      linear_combination z)
    apply ha
    funext i
    fin_cases i
    · exact h0
    · exact congrFun e 0
    · exact congrFun e 1
  · intro h1
    have e := kill 1 ![a 0,0,a 2] (by
      intro i
      have z := h i
      rw [h1,zero_mul,add_zero] at z
      simp [dotProduct,Fin.sum_univ_three]
      apply mul_eq_zero.mp
      linear_combination z)
    apply ha
    funext i
    fin_cases i
    · exact congrFun e 0
    · exact h1
    · exact congrFun e 2
  · intro h2
    have e := kill 0 ![0,a 0,a 1] (by
      intro i
      have z := h i
      rw [h2,zero_mul,add_zero] at z
      simp [dotProduct,Fin.sum_univ_three]
      apply mul_eq_zero.mp
      linear_combination z)
    apply ha
    funext i
    fin_cases i
    · exact congrFun e 1
    · exact congrFun e 2
    · exact h2

def toStandard (a : Three K) : Square3 K :=
  !![a 0*a 1,0,a 1*a 2; 0,0,a 1*a 2; 0,a 0*a 2,a 1*a 2]

def shiftConic (r : K) : Square3 K := !![1,2*r,r^2; 0,1,r; 0,0,1]

def conicEq (x : Three K) : Prop := x 0 * x 2 = x 1 ^ 2

omit [Fintype I] in
theorem standard_invertible (a : Three K) (h : a 0 ≠ 0 ∧ a 1 ≠ 0 ∧ a 2 ≠ 0) :
    (toStandard a).det ≠ 0 := by
  simp [toStandard,det_fin_three,h.1,h.2.1,h.2.2]

omit [Fintype I] in
theorem standard_eq (a x : Three K) (hx : a ⬝ᵥ mixed x = 0) :
    conicEq (toStandard a *ᵥ x) := by
  simp [conicEq,toStandard,mulVec,mixed,dotProduct,Fin.sum_univ_three] at hx ⊢
  linear_combination (a 0*a 1*a 2) * hx

omit [Fintype I] in
theorem shift_invertible (r : K) : (shiftConic r).det ≠ 0 := by
  simp [shiftConic,det_fin_three]

omit [Fintype I] in
theorem shift_eq (r : K) (x : Three K) (hx : conicEq x) :
    conicEq (shiftConic r *ᵥ x) := by
  simp [conicEq,shiftConic,mulVec,dotProduct,Fin.sum_univ_three] at hx ⊢
  linear_combination hx

theorem choose_shift [Infinite K] (u : I → Three K) (nz : ∀ i, u i ≠ 0)
    (eq : ∀ i, conicEq (u i)) : ∃ r : K, ∀ i, (shiftConic r *ᵥ u i) 0 ≠ 0 := by
  let p (i : I) := C (u i 0) + C (2 * u i 1) * X + C (u i 2)*X^2
  have pn (i) : p i ≠ 0 := by
    intro he
    have h0 := congrArg (fun f : K[X] => f.coeff 0) he
    have h2 := congrArg (fun f : K[X] => f.coeff 2) he
    simp [p] at h0 h2
    have h1 : u i 1 = 0 := by
      have e := eq i
      simp [conicEq,h0] at e
      exact eq_zero_of_pow_eq_zero e.symm
    apply nz i
    funext j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
  obtain ⟨r,hr⟩ := (Set.finite_iUnion (fun i => finite_setOfPred_isRoot (pn i))).exists_notMem
  refine ⟨r,?_⟩
  intro i he
  apply hr
  apply Set.mem_iUnion.mpr
  refine ⟨i,?_⟩
  change (p i).eval r = 0
  simp [p,shiftConic,mulVec,dotProduct,Fin.sum_univ_three] at he ⊢
  linear_combination he

end
end Rank39
