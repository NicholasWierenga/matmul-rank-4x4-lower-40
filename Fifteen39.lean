module

public import SilentLimit39

@[expose] public section

/-! One projected first-conductor dimension suffices for the
full dual kernel to have dimension at most fifteen. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}


theorem dual_orth :
    (dualTest a η).ker ≤ coordinateOrthogonal (M3 a η J * a.toCoefficients.gamma.range) := by
  apply (le_coordinateOrthogonal_mul_iff _ _ _).mpr
  rw [mul_le_iff_le_conductor]
  intro y hy
  apply mem_conductor.mpr
  rintro _ ⟨u,rfl⟩
  have k := DFunLike.congr_fun (LinearMap.mem_ker.mp hy) (u ᵥ* J)
  have z : gammaOut a (word a η J u * y) = 0 := by
    apply rowLinearEquiv.injective
    rw [map_zero]
    exact k
  apply Submodule.mem_orthogonalBilin.mpr
  rintro _ ⟨C,rfl⟩
  have e := congrArg (fun X => trace (X*C)) z
  change (∑ i, trace (a.W i * C) * (word a η J u * y) i) = 0
  simpa only [gammaOut,Fintype.linearCombination_apply,Matrix.sum_mul,
    Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul,Matrix.zero_mul,trace_zero,mul_comm] using e

theorem fifteen (fr : Frame a η J R) (hr : Fintype.card I = 39)
    (tiny : finrank K (D3 a η J) ≤ 1) : finrank K (dualTest a η).ker ≤ 15 := by
  have hm : finrank K (M3 a η J) = 3 := by
    rw [M3,LinearMap.finrank_range_of_inj (word_injective a η J fr.hη (rows_inj _ _ fr.hR))]
    simp [P3]
  let B := (dualTest a η).ker
  have h := two_conductor_dimension_sum_bound _ _ B fr.h1 hm dual_orth
  rw [a.finrank_range_gamma,Fintype.card_fin,hr] at h
  have le := Submodule.finrank_mono (conductor_le_of_one_mem B _ fr.h1)
  have high : finrank K B ≤ 39 := B.finrank_le.trans_eq (by rw [Module.finrank_fintype_fun_eq_card,hr])
  change finrank K B ≤ 15
  unfold D3 at tiny
  omega

end
end Length39
