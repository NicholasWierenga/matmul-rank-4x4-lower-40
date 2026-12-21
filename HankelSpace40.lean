module

public import HankelRead
public import LowEval40

@[expose] public section

namespace Length39.Hankel
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K : Type*} [Field K]

def prol (B : Submodule K (Chart K)) : Submodule K (P3 K →ₗ[K] Chart K) where
  carrier := {Y | (∀ u, Y u ∈ B) ∧ ∀ u v, v ᵥ* Y u = u ᵥ* Y v}
  zero_mem' := ⟨fun _ => B.zero_mem,by intros; simp⟩
  add_mem' := by
    intro X Y a b
    exact ⟨fun u => B.add_mem (a.1 u) (b.1 u),
      fun u v => by rw [LinearMap.add_apply,LinearMap.add_apply,vecMul_add,vecMul_add,a.2,b.2]⟩
  smul_mem' := by
    intro c Y a
    exact ⟨fun u => B.smul_mem c (a.1 u),
      fun u v => by rw [LinearMap.smul_apply,LinearMap.smul_apply,vecMul_smul,vecMul_smul,a.2]⟩

def good (B : Submodule K (Chart K)) (u : P3 K) : Prop :=
  u ≠ 0 ∧ 2 ≤ finrank K ((Rank38.rowEval u).domRestrict B).ker

end
end Length39.Hankel
