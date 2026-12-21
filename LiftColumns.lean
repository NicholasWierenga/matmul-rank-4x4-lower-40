module

public import DefectSection

@[expose] public section

/-! Reading a column after a fixed defect lift gives a linear
family of operators. The full physical space plus these maps
generates each projected space. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}

variable {D : Submodule K (Maps K)}


def columns (a : Square K I) (η : V K) : (I → K) →ₗ[K] V K →ₗ[K] Maps K where
  toFun z :=
    { toFun := fun y => column a η z y
      map_add' := by
        intro x y
        unfold column
        rw [map_add,LinearMap.add_comp]
      map_smul' := by
        intro c y
        unfold column
        rw [map_smul,LinearMap.smul_comp];rfl }
  map_add' := by
    intro z w
    apply LinearMap.ext
    intro y
    change column a η (z+w) y = column a η z y + column a η w y
    unfold column
    rw [map_add,LinearMap.comp_add]
  map_smul' := by
    intro c z
    apply LinearMap.ext
    intro y
    change column a η (c • z) y = c • column a η z y
    unfold column
    rw [map_smul,LinearMap.comp_smul]

abbrev standard (a : Square K I) (η f : V K) := (fullMaps a η).map (restrict f)

namespace Common
variable (C : Common a η)

def read (y : V K) : V K →ₗ[K] Maps K := ((columns a η).flip y).comp C.σ

theorem read_in (f y : V K) : restrict f (C.read y f) ∈ projectedMaps a η f :=
  projected_in (C.incident f) y

theorem read_eta (f : V K) : restrict f (C.read η f) = 0 := by
  apply LinearMap.ext
  intro u
  funext i
  have inF : η ⬝ᵥ (Pi.single i 1 ᵥ* block a η (C.σ f) u.val) = 0 :=
    (mem_matricesInto _ _).mp (block_mem _ _ (C.incident f) u.property) ⟨_,rfl⟩
  rw [dotProduct_comm,← dotProduct_mulVec,single_dotProduct,one_mul] at inF
  exact inF

theorem generates (A : Setting a η S v) (hf : f ∈ S)
    (sub : ∀ y, restrict f (C.read y f) ∈ standard a η f) :
    standard a η f = projectedMaps a η f := by
  apply le_antisymm (mapped_full _ _ _)
  apply Submodule.span_le.mpr
  rintro _ ⟨z,hz,y,rfl⟩
  obtain ⟨x,hx,w,hw,rfl⟩ := Submodule.mem_sup.mp ((C.full_plus A hf).ge hz)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  change restrict f (columns a η (x+c • C.σ f) y) ∈ standard a η f
  rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
  exact Submodule.add_mem _ ⟨_,full_in hx y,rfl⟩ (Submodule.smul_mem _ _ (sub y))

theorem extra [IsAlgClosed K] (A : Setting a η S v) (hr : Fintype.card I = 38)
    (one : finrank K (defects a η S v) = 1) (lift : Common a η) :
    ∃ f ∈ S, ∃ y, restrict f (lift.read y f) ∉ standard a η f := by
  by_contra! bad
  exact A.not_settled hr one (D:=fullMaps a η) (fun f hf => lift.generates A hf (bad f hf))

theorem independent {y : V K} (outside : restrict f (C.read y f) ∉ standard a η f) :
    y ∉ Submodule.span K {η} := by
  intro inside
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp inside
  apply outside
  change restrict f (columns a η (C.σ f) (c • η)) ∈ _
  rw [map_smul,map_smul,show restrict f (columns a η (C.σ f) η) = 0 from C.read_eta f,smul_zero]
  exact Submodule.zero_mem _

end Common
end
end High39.Last
