module

public import NoGlobal344

@[expose] public section

/-! Evaluate a physical test at its leading row, then reconstruct
against any two dual rows on the other sides. -/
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
variable (h : Chart a η)

abbrev liveSet (a : Rect K I) (η : V K) := {i | active (D a η) i}

def testAt : V K →ₗ[K] Left (K:=K) :=
  rowLinearEquiv.symm.toLinearMap.comp
    ((Rank344.H a η).subtype.comp h.atBase.symm.toLinearMap)

def coeff : V K →ₗ[K] (I → K) := a.toCoefficients.gamma.comp h.testAt

theorem test_row (x : V K) (u : Three K) : u ᵥ* h.testAt x = h.action u x := by
  have e := rowLinearEquiv.apply_symm_apply (h.atBase.symm x).val
  rw [rowLinearEquiv_apply] at e
  exact DFunLike.congr_fun e u

theorem test_mem (x : V K) : rowLinearEquiv (h.testAt x) ∈ Rank344.H a η := by
  change rowLinearEquiv (rowLinearEquiv.symm (h.atBase.symm x).val) ∈ _
  rw [LinearEquiv.apply_symm_apply]
  exact (h.atBase.symm x).property

theorem test_eq (C : Three K →ₗ[K] V K) (hc : C ∈ Rank344.H a η) :
    h.testAt (C h.e) = rowLinearEquiv.symm C := by
  apply rowLinearEquiv.injective
  rw [LinearEquiv.apply_symm_apply,rowLinearEquiv_apply]
  apply LinearMap.ext
  intro u
  rw [Matrix.vecMulLinear_apply,h.test_row,h.act _ _ hc]

theorem outside (i : I) (hi : i ∉ liveSet a η) (v : V K) : h.coeff v i = 0 := by
  let T : (Three K →ₗ[K] V K) →ₗ[K] K := (LinearMap.proj i).comp (asWord a)
  have sub : Rank344.H a η ≤ T.ker := by
    rw [Yrect_span _ _ h.frame.n.nonzero]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨d,u⟩,rfl⟩
    change asWord a (Yrect a η d u) i = 0
    have z : d.val i = 0 := by_contra fun hn => hi ⟨_,d.property,hn⟩
    rw [asWord_Yrect,Pi.mul_apply,z,mul_zero]
  have e : a.toCoefficients.gamma (rowLinearEquiv.symm (rowLinearEquiv (h.testAt v))) i = 0 :=
    sub (h.test_mem v)
  rw [LinearEquiv.symm_apply_apply] at e
  exact e

theorem inside (i : I) (hi : i ∈ liveSet a η) : ∃ v, h.coeff v i ≠ 0 := by
  obtain ⟨w,hw,wn⟩ := hi
  let d : D a η := ⟨w,hw⟩
  let C := Yrect a η d h.t.p
  refine ⟨C h.e,?_⟩
  change a.toCoefficients.gamma (h.testAt (C h.e)) i ≠ 0
  rw [h.test_eq _ (Yrect_mem _ _ h.frame.n.nonzero d h.t.p)]
  change asWord a (Yrect a η d h.t.p) i ≠ 0
  rw [asWord_Yrect,Pi.mul_apply]
  exact mul_ne_zero (h.live i) wn

theorem read (l : Dual K (V K)) (g : V K) (A : Test K) (v : V K) :
    l (g ᵥ* (A * h.testAt v)) =
      ∑ i, (h.coeff v i * a.toCoefficients.alpha A i) * l (g ᵥ* a.V i) := by
  rw [a.rotate.rotate.exact_formula]
  change l (g ᵥ* (∑ i, (h.coeff v i * a.toCoefficients.alpha A i) • a.V i)) = _
  rw [Matrix.vecMul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [vecMul_smul,map_smul,smul_eq_mul]

theorem detect (l : Dual K (V K)) (f : V K) (x v : V K) :
    (f ⬝ᵥ x) * l v =
      ∑ i, (h.coeff v i * rectWord a x h.e i) * l (f ᵥ* a.V i) := by
  have e := h.read l f (vecMulVec x h.e) v
  rw [vecMulVec_mul,h.test_row,h.one,End.one_apply,vecMul_vecMulVec,map_smul,smul_eq_mul] at e
  exact e

end Chart
end
end Rect33.Low.Six
#print axioms Rect33.Low.Six.Chart.detect
