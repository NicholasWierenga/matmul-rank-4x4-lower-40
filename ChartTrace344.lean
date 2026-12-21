module

public import CyclicOps344

@[expose] public section

/-! Dual coordinates of the second conductor at the leading square. -/
namespace Rect33.Low.Six
open Matrix Module MMRank Projection44 Rank344 Rank39 Rank38 Square39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] {a : Rect K I} {η : V K}
local instance : AddCommGroup (coordinateHyperplane η) :=
  Submodule.addCommGroup (R:=K) (M:=V K) _
local instance : AddCommGroup (Z a η) :=
  Submodule.addCommGroup (R:=K) (M:=I → K) _

abbrev G (η : V K) := coordinateHyperplane η →ₗ[K] V K

namespace Chart
variable (h : Chart a η)
set_option maxHeartbeats 700000 in
def coord : G η →ₗ[K] Module.Dual K (Z a η) where
  toFun g :=
    { toFun z := LinearMap.trace K (V K) (g.comp (B a η z h.e))
      map_add' := by intros;rw [map_add,LinearMap.add_apply,LinearMap.comp_add,map_add]
      map_smul' := by intros;rw [map_smul,LinearMap.smul_apply,LinearMap.comp_smul,map_smul];rfl }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change LinearMap.trace K (V K) ((x + y).comp (B a η z h.e)) = _
    rw [LinearMap.add_comp,map_add]
    rfl
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro z
    change LinearMap.trace K (V K) ((c • x).comp (B a η z h.e)) = _
    rw [LinearMap.smul_comp,map_smul]
    rfl

abbrev J := h.coord.ker
def KX : End K (G η) := h.X.compRight K

abbrev R := h.J ⊓ h.J.comap h.KX
abbrev labelX (i : I) := rectWord a η h.t.q i / rectWord a η h.t.p i
abbrev labelY (i : I) := rectWord a η h.t.r i / rectWord a η h.t.p i
abbrev onConic (i : I) := h.labelY i = h.labelX i ^ 2

theorem at_arg (u : Three K) (z : Z a η) :
    (B a η z h.e).comp (h.action u) = B a η z u := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (B a η z h.e (h.action u x)).val = (B a η z u x).val
  rw [← response_val,← response_val]
  exact congrArg (fun y : planeValues a η => y.val z) (h.observe u x)

theorem coord_act (g : G η) (u : Three K) (z : Z a η) :
    h.coord ((h.action u).comp g) z =
      LinearMap.trace K (V K) (g.comp (B a η z u)) := by
  change LinearMap.trace K (V K) (((h.action u).comp g).comp (B a η z h.e)) = _
  rw [LinearMap.comp_assoc,LinearMap.trace_comp_comm',LinearMap.comp_assoc,h.at_arg]

theorem coord_arg (u : Three K) (i : I) (z : Z a η) :
    h.coord ((h.action u).comp (restrictedRows a η i)) z =
      rectWord a η u i * z.val i := by
  rw [h.coord_act]
  have e : (restrictedRows a η i).comp (B a η z u) =
      (realize a η z u * a.V i)ᵀ.mulVecLin := by
    apply LinearMap.ext
    intro x
    change (B a η z u x).val ᵥ* a.V i = (realize a η z u * a.V i)ᵀ *ᵥ x
    rw [← response_val,← vecMul_transpose,transpose_transpose]
    change (x ᵥ* realize a η z u) ᵥ* a.V i = _
    rw [vecMul_vecMul]
  rw [e]
  change LinearMap.trace K (V K) (Matrix.toLin' (realize a η z u * a.V i)ᵀ) = _
  rw [Matrix.trace_toLin'_eq,Matrix.trace_transpose,trace_mul_comm]
  exact congrFun (beta_realize a η z u) i

end Chart
end
end Rect33.Low.Six
#print axioms Rect33.Low.Six.Chart.coord_arg
