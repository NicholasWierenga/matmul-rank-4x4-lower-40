module

public import TwoRows39

@[expose] public section

/-! Agreement of two affine corrections follows from one
additional center in their pencil. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last DefectRatio
variable {v : V K} {D : Submodule K (Maps K)}

namespace System

omit [Fintype I] in
theorem compatible (F : V K →ₗ[K] Maps K) (fn : f ≠ 0)
    {p q b : V K} (fp : f ⬝ᵥ p = 0) (fq : f ⬝ᵥ q = 0)
    (gp : g ⬝ᵥ p = 0) (gq : g ⬝ᵥ q = 0) (inj : Function.Injective (pair D p q))
    (fb : f ⬝ᵥ b = 0) (gb : g ⬝ᵥ b ≠ 0)
    {c : K} (cn : c ≠ 0) {x y z : V K}
    (hx : F f - tensor f x ∈ D) (hy : F g - tensor g y ∈ D)
    (hz : F (f+c • g) - tensor (f+c • g) z ∈ D) : y = x := by
  let M := tensor f (z - x) + c • tensor g (z - y)
  have md : M ∈ D := by
    have h := D.sub_mem (D.add_mem hx (D.smul_mem c hy)) hz
    rw [map_add,map_smul,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply] at h
    have e : M = F f - tensor f x + c • (F g - tensor g y) -
        (F f + c • F g - (tensor f z + c • tensor g z)) := by
      unfold M
      rw [map_sub,map_sub,smul_sub,smul_sub]
      abel
    rw [e]
    exact h
  have ex (u : V K) : M u = (f ⬝ᵥ u) • (z-x) + c • (g ⬝ᵥ u) • (z-y) := rfl
  have nil : M = 0 := by
    have zero : pair D p q ⟨M,md⟩ = 0 := by
      change (M p,M q) = (0,0)
      rw [ex,ex,fp,fq,gp,gq];simp
    exact congrArg Subtype.val (inj (zero.trans (map_zero _).symm))
  have yz := ex b
  rw [nil,LinearMap.zero_apply,fb,zero_smul,zero_add] at yz
  have zy : z = y := sub_eq_zero.mp
    ((smul_eq_zero.mp ((smul_eq_zero.mp yz.symm).resolve_left cn)).resolve_left gb)
  obtain ⟨u,hu⟩ := exists_dotProduct_eq_one _ fn
  have zx := ex u
  rw [nil,LinearMap.zero_apply,zy,sub_self,smul_zero,smul_zero,add_zero,dotProduct_comm f u,
    hu,one_smul] at zx
  exact sub_eq_zero.mp zx.symm

end System
end
end Length39.Section
