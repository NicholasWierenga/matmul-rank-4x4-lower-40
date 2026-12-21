module

public import AfterEqual

@[expose] public section

/-! At a nonzero projected parameter, evaluation against a nonzero
middle row has rank at least three. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

open scoped Classical
variable {R : Test K} {b : V K}

theorem atom (a : Square K I) (η v b : V K) (i : I) :
    readAt v b (dualTest a η (Pi.single i 1)) = words a η v i • (b ᵥ* a.W i) := by
  change rowLinearEquiv (gammaOut a (words a η v * Pi.single i 1)) b = _
  rw [rowLinearEquiv_apply,vecMulLinear_apply]
  rw [gammaOut,Fintype.linearCombination_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.mul_apply,Pi.single_eq_same,mul_one,vecMul_smul]
  intro j _ h
  rw [Pi.mul_apply,Pi.single_eq_of_ne h,mul_zero,zero_smul]

abbrev evaluatedDual (a : Square K I) (η v b : V K) :=
  (dualTest a η).range.map (readAt v b)

theorem supported_at (p : V K) (hp : p ∈ coordinateOrthogonal (evaluatedDual a η r b)) :
    vecMulVec p b ∈ a.toCoefficients.supportedTests {i | words a η r i = 0} := by
  apply (Coefficients.mem_supportedTests _ _ _).mpr
  intro i hi
  have e := hp _ (Submodule.mem_map_of_mem
    (show dualTest a η (Pi.single i 1) ∈ (dualTest a η).range from ⟨_,rfl⟩))
  rw [atom] at e
  change (words a η r i • (b ᵥ* a.W i)) ⬝ᵥ p = 0 at e
  rw [smul_dotProduct,smul_eq_mul] at e
  change trace (a.W i * vecMulVec p b) = 0
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec]
  exact (mul_eq_zero.mp e).resolve_left hi

theorem eval_lower [Infinite K] (rd : Ready a η J R f) (hr : Fintype.card I = 38)
    (un : u ≠ 0) (bn : b ≠ 0) :
    3 ≤ finrank K (evaluatedDual a η (u ᵥ* J) b) := by
  let G := {i | words a η (u ᵥ* J) i = 0}
  have sub : coordinateOrthogonal (evaluatedDual a η (u ᵥ* J) b) ≤ groupCore a G := by
    intro p hp
    exact simple_in_core a G p b bn ((Coefficients.mem_supportedTests _ _ _).mp (supported_at p hp))
  have nz : word a η J u ≠ 0 := fun h => un (word_injective _ _ _ rd.core.hη
    (rows_inj _ _ rd.core.hR) (h.trans (map_zero _).symm))
  have small := small_core a η J R rd.core rd.nonzero hr G (word a η J u)
    ⟨_,rfl⟩ nz (fun _ h => h)
  have hi := (Submodule.finrank_mono sub).trans small
  rw [finrank_coordinateOrthogonal,Fintype.card_fin] at hi
  exact (show ∀ k : ℕ, 4-k ≤ 1 → 3 ≤ k by omega) _ hi

end
end High39
