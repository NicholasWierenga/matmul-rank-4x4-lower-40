module

public import SixAxes344

@[expose] public section

/-! First labels in an arbitrary root frame, before normalization. -/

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

def rotateAxes (v : Axes K) : Axes K :=
  (dotProductEquiv K (Fin 3)).trans (v.dualMap.trans (dotProductEquiv K (Fin 3)).symm)

def coeffMap (a : Rect K I) (v : Axes K) (i : I) : V K →ₗ[K] Three K :=
  (rotateAxes v).toLinearMap.comp (a.U i).mulVecLin

theorem coeff_dot (v : Axes K) (i : I) (x : Three K) :
    x ⬝ᵥ coeffMap a v i η = rectWord a η (v x) i := by
  rw [rectWord_value]
  let E := dotProductEquiv K (Fin 3)
  have eq := DFunLike.congr_fun (E.apply_symm_apply (v.dualMap (E (points a η i)))) x
  rw [dotProduct_comm,dotProduct_comm (v x)]
  exact eq

theorem coeff_word (v : Axes K) (i : I) (x y z : K) :
    rectWord a η (v (xyz x y z)) i =
      x * coeffMap a v i η 0 + y * coeffMap a v i η 1 + z * coeffMap a v i η 2 := by
  rw [← coeff_dot,dotProduct,Fin.sum_univ_three]
  rfl

theorem scaled_word (a : Rect K I) (c : I → Kˣ) (y : V K) (u : Three K) (i : I) :
    rectWord (a.rescale c) y u i = ((c i)⁻¹ : Kˣ).val * rectWord a y u i := by
  rw [rectWord_value,rectWord_value,points,points]
  change u ⬝ᵥ (((c i)⁻¹ : Kˣ).val • a.U i) *ᵥ y = _
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul]

theorem scaled_coeff (a : Rect K I) (c : I → Kˣ) (C : Left (K:=K)) (i : I) :
    (a.rescale c).toCoefficients.gamma C i = (c i).val * a.toCoefficients.gamma C i := by
  change trace ((c i).val • a.W i * C) = (c i).val * trace (a.W i * C)
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul]

theorem coeff_surj (v : Axes K) (i : I) (big : 3 ≤ (a.U i).rank) :
    Function.Surjective (coeffMap a v i) := by
  have onto : Function.Surjective (a.U i).mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    exact le_antisymm (Submodule.finrank_le _) (by simpa only [Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] using (show 3 ≤ finrank K (a.U i).mulVecLin.range from big))
  exact (rotateAxes v).surjective.comp onto

end Chart
end
end Rect33.Low.Six

#print axioms Rect33.Low.Six.Chart.coeff_word

