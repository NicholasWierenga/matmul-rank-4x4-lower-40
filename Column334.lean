module

public import Probe334

@[expose] public section

/-! The compatible column maps form a nonsingular pencil when e = 6. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Alg K I) (η : P K)
abbrev Col (K : Type*) [Field K] := P K →ₗ[K] S K

def compatible : Submodule K (Col K) where
  carrier := {D | ∀ C ∈ Phys a η, ∀ u v : P K, D v ⬝ᵥ (u ᵥ* C) = D u ⬝ᵥ (v ᵥ* C)}
  zero_mem' := by intro C _ u v; simp
  add_mem' := by
    intro D G hD hG C hC u v
    rw [LinearMap.add_apply,LinearMap.add_apply,add_dotProduct,add_dotProduct,
      hD C hC u v,hG C hC u v]
  smul_mem' := by
    intro c D hD C hC u v
    rw [LinearMap.smul_apply,LinearMap.smul_apply,smul_dotProduct,smul_dotProduct,hD C hC u v]

theorem compatible_zero (D : Col K) (hd : D ∈ compatible a η)
    (y : S K) (hy : y ∈ D.range) (u : P K) (hu : u ∈ D.ker) (C) (hc : C ∈ Phys a η) :
    matrixTracePairing C (vecMulVec y u) = 0 := by
  obtain ⟨v,rfl⟩ := hy
  rw [matrixTracePairing_apply,vecMulVec_mul,trace_vecMulVec,hd C hc u v,
    LinearMap.mem_ker.mp hu,zero_dotProduct]

variable [IsAlgClosed K] (w : Window a η) (he : finrank K (E a η) = 6)
include w he

theorem compatible_range (D : Col K) (hd : D ∈ compatible a η)
    (u : P K) (hu : u ∈ D.ker) (un : u ≠ 0) : finrank K D.range ≤ 1 := by
  let J : D.range →ₗ[K] Test K := ((vecMulVecBilin K K).flip u).domRestrict D.range
  apply no_simple_plane a η J w he
  · intro y C hc
    exact compatible_zero a η D hd y.val y.property u hu C hc
  · exact fun y hy => ⟨y.val,u,fun h => hy (Subtype.ext h),un,rfl⟩

theorem compatible_kernel (D : Col K) (hd : D ∈ compatible a η)
    (y : S K) (hy : y ∈ D.range) (yn : y ≠ 0) : finrank K D.ker ≤ 1 := by
  let J : D.ker →ₗ[K] Test K := (vecMulVecBilin K K y).domRestrict D.ker
  apply no_simple_plane a η J w he
  · intro u C hc
    exact compatible_zero a η D hd y hy u.val u.property C hc
  · exact fun u hu => ⟨y,u.val,yn,fun h => hu (Subtype.ext h),rfl⟩

theorem compatible_injective (D : Col K) (hd : D ∈ compatible a η) (dn : D ≠ 0) :
    Function.Injective D := by
  apply LinearMap.ker_eq_bot.mp
  by_contra h
  obtain ⟨u,hu,un⟩ := D.ker.ne_bot_iff.mp h
  have nonempty : D.range ≠ ⊥ := fun e => dn (LinearMap.range_eq_bot.mp e)
  obtain ⟨y,hy,yn⟩ := D.range.ne_bot_iff.mp nonempty
  have low := compatible_range a η w he D hd u hu un
  have high := compatible_kernel a η w he D hd y hy yn
  have dim := D.finrank_range_add_finrank_ker
  rw [show finrank K (P K) = 3 by simp [P]] at dim
  omega

theorem compatible_dim : finrank K (compatible a η) ≤ 2 := by
  let _ : AddCommGroup (compatible a η) :=
    Submodule.addCommGroup (R := K) (M := Col K) (compatible a η)
  apply Pencil.bound (K := K) (A := ↥(compatible a η)) (W := S K) (r := 3) (show finrank K (S K) = 3+1 by simp [S])
    (compatible a η).subtype
  intro D u h
  by_cases hd : D.val = 0
  · exact Or.inl (Subtype.ext hd)
  exact Or.inr ((compatible_injective a η w he D.val D.property hd)
    (h.trans (map_zero D.val).symm))

end
end Rank334

#print axioms Rank334.compatible_dim
