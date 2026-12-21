module

public import SupportLine39
public import Inactive39

@[expose] public section

/-! Matrices with columns in a subspace. Define the weighted
first-factor map associated with the decomposable word. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}


def columnsIn (H : Submodule K (V K)) : Submodule K (M4 K) :=
  (matricesInto (S:=Fin 4) H).map
    (transposeLinearEquiv (Fin 4) (Fin 4) K K).toLinearMap

omit [Fintype I] in
theorem columns_dim (H : Submodule K (V K)) : finrank K (columnsIn H) = 4 * finrank K H := by
  rw [columnsIn,LinearEquiv.finrank_map_eq,finrank_matricesInto,Fintype.card_fin]

omit [Fintype I] in
theorem columns_iff (H : Submodule K (V K)) (A : M4 K) :
    A ∈ columnsIn H ↔ ∀ x : V K, A *ᵥ x ∈ H := by
  constructor
  · rintro ⟨B,hB,rfl⟩ x
    change B.transpose *ᵥ x ∈ H
    rw [mulVec_transpose]
    exact (mem_matricesInto _ _).mp hB ⟨x,rfl⟩
  intro h
  refine ⟨A.transpose,(mem_matricesInto _ _).mpr ?_,transpose_transpose _⟩
  rintro _ ⟨x,rfl⟩
  rw [vecMulLinear_apply,vecMul_transpose]
  exact h x

namespace Decomposable
variable (A : Decomposable a η)

abbrev H := coordinateHyperplane A.h.val

theorem dim : finrank K A.H = 3 :=
  Nat.add_right_cancel (hyper_dim _ (show A.h.val ≠ 0 from fun e => A.hn (Subtype.ext e)))

def weighted : M4 K →ₗ[K] (I → K) :=
  (LinearMap.mulRight K A.z.val).comp a.toCoefficients.alpha

theorem one [Infinite K] : finrank K A.weighted.ker ≤ 1 := by
  apply support_line a.rotate _ A.zeros
  intro C hC i hi
  have nz : A.z.val i ≠ 0 := hi
  have z : a.toCoefficients.alpha C i * A.z.val i = 0 :=
    congrFun (LinearMap.mem_ker.mp hC) i
  exact (mul_eq_zero.mp z).resolve_right nz

theorem product : (columnsIn A.H).map A.weighted ≤ (dualTest a η).ker := by
  rintro _ ⟨C,hC,rfl⟩
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro u
  have zero : realize a η A.z u * C = 0 := by
    ext i j
    have e := A.kills (C *ᵥ Pi.single j 1) ((columns_iff _ _).mp hC _) u
    rw [mulVec_mulVec] at e
    simpa using congrFun e i
  change rowLinearEquiv (gammaOut a (words a η u * (a.toCoefficients.alpha C * A.z.val))) = 0
  rw [mul_left_comm,← beta_realize,gammaOut_mul,zero,map_zero]

end Decomposable
end
end Length39
