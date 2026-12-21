module

public import FiniteLift

@[expose] public section

/-! All second matrices supported on a rank-two response are
obtained from the six-dimensional full conductor. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

abbrev Read (a : Square K I) (η : V K) :=
  FullOutput a η →ₗ[K] coordinateHyperplane η
abbrev lowRows (a : Square K I) (η : V K) : Set (V K) :=
  {v | v ≠ 0 ∧ 2 ≤ finrank K (response a η v).ker}

def matrix (a : Square K I) (η : V K) (F : Read a η) : V K →ₗ[K] M4 K where
  toFun v := rowLinearEquiv.symm ((coordinateHyperplane η).subtype.comp (F.comp (response a η v)))
  map_add' := by
    intro v w
    rw [map_add,LinearMap.comp_add,LinearMap.comp_add,map_add]
  map_smul' := by
    intro c v
    rw [map_smul,LinearMap.comp_smul,LinearMap.comp_smul,map_smul];rfl

def reading (a : Square K I) (η : V K) (v : V K) : Read a η →ₗ[K] M4 K where
  toFun F := matrix a η F v
  map_add' := by
    intro F G
    change rowLinearEquiv.symm ((coordinateHyperplane η).subtype.comp ((F+G).comp (response a η v))) = _
    rw [LinearMap.add_comp,LinearMap.comp_add,map_add]
    rfl
  map_smul' := by
    intro c F
    change rowLinearEquiv.symm ((coordinateHyperplane η).subtype.comp ((c • F).comp (response a η v))) = _
    rw [LinearMap.smul_comp,LinearMap.comp_smul,map_smul]
    rfl

theorem full_onto (prep : Prepared a η) (six : finrank K (fullZ a η) = 6)
    (v : V K) (hv : v ∈ lowRows a η) :
    ((LinearMap.mulLeft K (words a η v)).domRestrict (fullZ a η)).range =
      smallCode a η (response a η v).ker := by
  let G := (LinearMap.mulLeft K (words a η v)).domRestrict (fullZ a η)
  have nz (z : fullZ a η) (e : G z = 0) : z = 0 := by
    have mn : words a η v ≠ 0 := fun eq =>
      hv.1 (words_injective _ _ prep.hη (eq.trans (map_zero _).symm))
    have mem := conductor_le_of_one_mem (B0 a η) _ prep.h1 z.property
    exact Subtype.ext ((prep.hnz _ (words_mem _ _ v) _ mem e).resolve_left mn)
  let L := (response a η v).ker
  have sub : G.range ≤ smallCode a η L := by
    rintro _ ⟨z,rfl⟩
    let F := (realize a η z v).vecMulLinear.codRestrict (coordinateHyperplane η)
      (fun x => (mem_matricesInto _ _).mp (realize_mem _ _ z v) ⟨x,rfl⟩)
    refine ⟨F,?_,?_⟩
    · change F ∈ smallRows η L
      rw [smallRows,Submodule.mem_iInf]
      intro p
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      exact DFunLike.congr_fun (LinearMap.mem_ker.mp p.property) z
    have eq : (coordinateHyperplane η).subtype.comp F = rowLinearEquiv (realize a η z v) := by
      rw [rowLinearEquiv_apply];rfl
    change a.toCoefficients.beta (rowLinearEquiv.symm ((coordinateHyperplane η).subtype.comp F)) = _
    rw [eq,LinearEquiv.symm_apply_apply]
    exact beta_realize a η z v
  have cap := (Submodule.finrank_map_le (a.betaOnLinearInto (coordinateHyperplane η))
    (smallRows η L)).trans (smallRows_dim η prep.hη L)
  exact (six_full (K:=K) (X:=fullZ a η) (Y:=I → K) G _ _ six cap hv.2 nz sub).1

theorem full_lifts (prep : Prepared a η) (six : finrank K (fullZ a η) = 6)
    (v : V K) (hv : v ∈ lowRows a η) (F : Read a η) :
    ∃ z : fullZ a η, words a η v * z.val = a.toCoefficients.beta (matrix a η F v) := by
  apply (full_onto prep six v hv).ge
  refine ⟨F.comp (response a η v),?_,rfl⟩
  change F.comp (response a η v) ∈ smallRows η (response a η v).ker
  rw [smallRows,Submodule.mem_iInf]
  intro p
  rw [LinearMap.mem_ker]
  change F (response a η v p.val) = 0
  rw [LinearMap.mem_ker.mp p.property,map_zero]

end
end High39
