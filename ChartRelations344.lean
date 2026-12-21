module

public import ChartTrace344

@[expose] public section

/-! The two physical equations satisfied by every coefficient
matrix, together with the predecessor condition on the conic. -/
namespace Rect33.Low.Six
open Matrix Module MMRank Projection44 Rank344 Rank39 Rank38 Square39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] {a : Rect K I} {η : V K}
local instance : AddCommGroup (coordinateHyperplane η) :=
  Submodule.addCommGroup (R:=K) (M:=V K) _
local instance : AddCommGroup (Z a η) :=
  Submodule.addCommGroup (R:=K) (M:=I → K) _

namespace Chart
variable (h : Chart a η)

theorem first_read (i : I) (z : Z a η) :
    h.coord (restrictedRows a η i) z = rectWord a η h.t.p i * z.val i := by
  have e := h.coord_arg h.t.p i z
  rw [h.lead] at e
  exact e

theorem relX (i : I) :
    h.KX (restrictedRows a η i) - h.labelX i • (restrictedRows a η i) ∈ h.J := by
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro z
  rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,h.first_read]
  change h.coord ((h.action h.t.q).comp (restrictedRows a η i)) z - _ = 0
  rw [h.coord_arg,smul_eq_mul,← mul_assoc,show h.labelX i * _ = _ from
    div_mul_cancel₀ _ (h.live i),sub_self]

theorem relY [IsAlgClosed K] [CharZero K] (i : I) :
    h.KX (h.KX (restrictedRows a η i)) - h.labelY i • (restrictedRows a η i) ∈ h.J := by
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro z
  rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,h.first_read]
  change h.coord ((h.X * h.X).comp (restrictedRows a η i)) z - _ = 0
  rw [← sq,← h.tail,h.coord_arg,smul_eq_mul,← mul_assoc,show h.labelY i * _ = _ from
    div_mul_cancel₀ _ (h.live i),sub_self]

theorem in_pre [IsAlgClosed K] [CharZero K] (i : I) (on : h.onConic i) :
    h.KX (restrictedRows a η i) - h.labelX i • (restrictedRows a η i) ∈ h.R := by
  let g := restrictedRows a η i
  refine ⟨h.relX i,?_⟩
  change h.KX (h.KX g - h.labelX i • g) ∈ h.J
  have eq : h.KX (h.KX g - h.labelX i • g) = (h.KX (h.KX g) - h.labelY i • g)
      - h.labelX i • (h.KX g - h.labelX i • g) := by
    rw [show h.labelY i = _ from on,map_sub,map_smul,sq,mul_smul,smul_sub]
    abel
  rw [eq]
  exact h.J.sub_mem (h.relY i) (h.J.smul_mem _ (h.relX i))

theorem active_on (i : I) (hi : active (D a η) i) : h.onConic i := by
  have conic := h.g.conic h.frame.hd i hi
  unfold onConic labelY labelX t
  rw [div_pow,← conic]
  field_simp [h.live]

end Chart
end
end Rect33.Low.Six
#print axioms Rect33.Low.Six.Chart.in_pre
#print axioms Rect33.Low.Six.Chart.active_on
