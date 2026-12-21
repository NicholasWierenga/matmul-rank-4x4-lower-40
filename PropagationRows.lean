module

public import Propagate
public import TransposePencil

@[expose] public section

/-! A column-pencil version of the propagation identity. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)


variable (η : V K) (J : Chart K)

structure Tangent where
  R : Test K
  fr : Frame a η J R
  hr : Fintype.card I = 38
  hd : finrank K (D3 a η J) = 5
  hz : finrank K (Z3 a η J) = 3
  star : M3 a η J * Rank344.D a η = Rank344.E a η
  u₀ : P3 K
  h₀ : word a η J u₀ = 1

namespace Tangent
variable {a η J} (T : Tangent a η J)
include T

theorem kill [Infinite K] (C : M4 K) (hc : C ∈ Rank344.Phys a η)
    (low : finrank K (J*C).vecMulLinear.range ≤ 1)
    (off : J*C = 0 ∨ T.u₀ ᵥ* (J*C) ≠ 0)
    (u : P3 K) (hu : u ᵥ* (J*C) = 0) (x : V K) (z : Z3 a η J) (y : V K) :
    transposeColumn (column a η J z y) (x ᵥ* C) ⬝ᵥ u = 0 := by
  rw [transpose_pair]
  change (x ᵥ* C) ⬝ᵥ (second a η J z u *ᵥ y) = 0
  rw [dotProduct_mulVec,propagate _ _ _ T.R T.fr T.hr T.hd T.hz T.star T.u₀ T.h₀ C hc low
    off u hu x z,zero_dotProduct]

theorem zero [Infinite K] (C : M4 K) (hc : C ∈ Rank344.Phys a η)
    (h : J*C = 0) (x : V K) (z : Z3 a η J) (y : V K) :
    transposeColumn (column a η J z y) (x ᵥ* C) = 0 := by
  have low : finrank K (J*C).vecMulLinear.range ≤ 1 := by
    have zero : (J*C).vecMulLinear.range = ⊥ := by rw [h];simp
    rw [zero,finrank_bot]
    decide
  funext i
  have eq := T.kill C hc low (Or.inl h) (Pi.single i 1) (by rw [h,vecMul_zero]) x z y
  simpa using eq

theorem line [Infinite K] (C : M4 K) (hc : C ∈ Rank344.Phys a η)
    (p : P3 K) (q : V K) (qn : q ≠ 0) (h : J*C = vecMulVec p q)
    (off : T.u₀ ⬝ᵥ p ≠ 0) (x : V K) (z : Z3 a η J) (y : V K) :
    ∃ s : K, transposeColumn (column a η J z y) (x ᵥ* C) = s • p := by
  have small : (J*C).vecMulLinear.range ≤ Submodule.span K {q} := by
    rintro _ ⟨u,rfl⟩
    rw [vecMulLinear_apply,h,vecMul_vecMulVec]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  have low := (Submodule.finrank_mono small).trans_eq (finrank_span_singleton qn)
  have good : T.u₀ ᵥ* (J*C) ≠ 0 := by
    rw [h,vecMul_vecMulVec]
    exact smul_ne_zero off qn
  let r := transposeColumn (column a η J z y) (x ᵥ* C)
  have mem : r ∈ Submodule.span K {p} := by
    by_contra no
    obtain ⟨L,hn,hL⟩ := Submodule.exists_le_ker_of_notMem no
    let u := (dotProductEquiv K (Fin 3)).symm L
    have eq (v : P3 K) : u ⬝ᵥ v = L v :=
      DFunLike.congr_fun ((dotProductEquiv K (Fin 3)).apply_symm_apply L) v
    have hp : u ⬝ᵥ p = 0 := by rw [eq];exact hL (Submodule.subset_span (by simp))
    have hu : u ᵥ* (J*C) = 0 := by rw [h,vecMul_vecMulVec,hp,zero_smul]
    apply hn
    rw [← eq,dotProduct_comm]
    exact T.kill C hc low (Or.inr good) u hu x z y
  obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp mem
  exact ⟨c,eq.symm⟩

end Tangent
end
end Square39
