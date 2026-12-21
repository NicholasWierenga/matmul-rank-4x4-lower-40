module

public import Setup39

@[expose] public section

/-! Symmetric first prolongation of a space of matrices. -/
namespace Length39
open Matrix Module MMRank Projection44
noncomputable section
variable {K : Type*} [Field K]

def prolong (E : Submodule K (M4 K)) : Submodule K (V K →ₗ[K] M4 K) where
  carrier := {Y | (∀ u, Y u ∈ E) ∧ ∀ u v, u ᵥ* Y v = v ᵥ* Y u}
  zero_mem' := ⟨fun _ => E.zero_mem, fun u v => by simp⟩
  add_mem' := by
    rintro A B ⟨a,h⟩ ⟨b,k⟩
    refine ⟨fun u => E.add_mem (a u) (b u),?_⟩
    intro u v
    rw [LinearMap.add_apply,LinearMap.add_apply,vecMul_add,vecMul_add,h u v,k u v]
  smul_mem' := by
    rintro c A ⟨a,h⟩
    refine ⟨fun u => E.smul_mem c (a u),?_⟩
    intro u v
    rw [LinearMap.smul_apply,LinearMap.smul_apply,vecMul_smul,vecMul_smul,h u v]

theorem mem_prolong {E : Submodule K (M4 K)} {Y : V K →ₗ[K] M4 K} :
    Y ∈ prolong E ↔ (∀ u, Y u ∈ E) ∧ ∀ u v, u ᵥ* Y v = v ᵥ* Y u :=
  Iff.rfl

end
end Length39
