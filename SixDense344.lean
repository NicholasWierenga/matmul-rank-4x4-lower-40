module

public import SixRatio344

@[expose] public section

/-! Density is used only for linear, quadratic and fourth-degree
identities in the distinguished middle direction. -/

namespace Rect33.Low.Six
open Matrix Module MMRank Projection44 Rank344 Rank39 Rank38 Square39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] {a : Rect K I} {η : V K}
local instance : AddCommGroup (coordinateHyperplane η) :=
  Submodule.addCommGroup (R:=K) (M:=V K) _
local instance : AddCommGroup (Z a η) :=
  Submodule.addCommGroup (R:=K) (M:=I → K) _
open Rect33.Orbit
namespace Chart

def Thick (S : V K → Prop) : Prop :=
  ∀ p : MvPolynomial (Fin 4) K, p ≠ 0 → ∃ θ, S θ ∧ MvPolynomial.eval θ p ≠ 0

theorem thick_piece {J : Type*} [Finite J] (S : J → V K → Prop)
    (dense : Thick (fun θ => ∃ j, S j θ)) : ∃ j, Thick (S j) := by
  classical
  let _ := Fintype.ofFinite J
  by_contra! bad
  unfold Thick at bad
  push Not at bad
  choose p pn avoid using bad
  obtain ⟨g,gn,hit⟩ := polynomial_open_finset p pn
  obtain ⟨θ,⟨j,hj⟩,open'⟩ := dense g gn
  exact hit θ open' j (avoid j θ hj)

namespace Thick
variable {S : V K → Prop} (h : Thick S)
include h

theorem some : ∃ θ, S θ := by
  obtain ⟨θ,hθ,_⟩ := h 1 one_ne_zero
  exact ⟨θ,hθ⟩

theorem extend (p : MvPolynomial (Fin 4) K)
    (zero : ∀ θ, S θ → MvPolynomial.eval θ p = 0) : ∀ θ, MvPolynomial.eval θ p = 0 := by
  by_cases e : p = 0
  · simp [e]
  obtain ⟨θ,hθ,hit⟩ := h p e
  exact (hit (zero θ hθ)).elim

def form (l : Dual K (V K)) : MvPolynomial (Fin 4) K :=
  ∑ j, MvPolynomial.X j * MvPolynomial.C (l (Pi.single j 1))

omit h in
theorem value (l : Dual K (V K)) (θ) :
    MvPolynomial.eval θ (form l) = l θ := by
  have e : ∑ j, θ j • (Pi.single j 1 : V K) = θ := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  have eq := congrArg l e
  simp only [map_sum,map_smul,smul_eq_mul] at eq
  simpa only [form,map_sum,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C] using eq

theorem linear (l : Dual K (V K)) (zero : ∀ θ, S θ → l θ = 0) : ∀ θ, l θ = 0 := by
  simpa only [value] using h.extend (form l) (by simpa only [value] using zero)

theorem conic (p q r : Dual K (V K))
    (zero : ∀ θ, S θ → p θ * r θ = q θ ^ 2) : ∀ θ, p θ * r θ = q θ ^ 2 := by
  intro θ
  have e := h.extend (form p * form r - form q ^ 2)
    (by simpa only [map_sub,map_pow,map_mul,value,sub_eq_zero] using zero) θ
  rwa [map_sub,map_mul,map_pow,value,value,value,sub_eq_zero] at e

theorem cross (P Q : V K →ₗ[K] Three K)
    (zero : ∀ θ, S θ → num (P θ) * den (Q θ) = den (P θ) * num (Q θ)) :
    ∀ θ, num (P θ) * den (Q θ) = den (P θ) * num (Q θ) := by
  let p := fun (i : Fin 3) => form ((LinearMap.proj i).comp P)
  let q := fun (i : Fin 3) => form ((LinearMap.proj i).comp Q)
  let F := p 0 * (p 2 - p 1) * (q 1 * (q 2 - q 0)) -
    p 1 * (p 2 - p 0) * (q 0 * (q 2 - q 1))
  have e (θ : V K) : MvPolynomial.eval θ F =
      num (P θ) * den (Q θ) - den (P θ) * num (Q θ) := by
    simp only [F,p,q,map_sub,map_mul,value]
    rfl
  simpa only [e,sub_eq_zero] using h.extend F (by simpa only [e,sub_eq_zero] using zero)

end Thick

end Chart
end
end Rect33.Low.Six

#print axioms Rect33.Low.Six.Chart.Thick.cross
