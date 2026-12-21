module

public import Endpoint

@[expose] public section

/-! A decomposition whose middle coefficient matrices all have rank
at most one requires at least 64 terms by a different flattening. -/
namespace Rank38
open MMRank Matrix Module Projection44
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

theorem rank_one_cost (h : ∀ i, (a.V i).rank ≤ 1) : 64 ≤ Fintype.card I := by
  choose x y he using fun i => exists_vecMulVec_of_rank_le_one (a.V i) (h i)
  let g : (Fin 4 → M4 K) →ₗ[K] (I → K) :=
    LinearMap.pi fun i => ∑ j : Fin 4, y i j •
      ((LinearMap.proj i).comp (a.toCoefficients.alpha.comp (LinearMap.proj j)))
  have form (A : Fin 4 → M4 K) (i : I) :
      g A i = ∑ j, y i j * trace (a.U i * A j) := by
    simp [g,LinearMap.sum_apply,Coefficients.alpha,traceCoordinates]
  have inj : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro A hA
    have zero (q : Fin 4) : (∑ j : Fin 4, Matrix.single j q 1 * A j) = 0 := by
      have tr (i : I) (j : Fin 4) :
          trace (a.V i * Matrix.single j q 1) = x i q * y i j := by
        rw [← he]
        simp [trace,Matrix.mul_apply,Matrix.single_apply,vecMulVec,ite_and]
      refine Eq.trans (Finset.sum_congr rfl fun j _ => a.exact_formula (A j) (Matrix.single j q 1)) ?_
      simp only [Coefficients.evaluate,tr]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      rw [← Finset.sum_smul]
      have e : (∑ j, trace (a.U i * A j) * (x i q * y i j)) = x i q * g A i := by
        rw [form,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [e,hA,Pi.zero_apply,mul_zero,zero_smul]
    ext j q r
    have hqr := congrArg (fun C : M4 K => C j r) (zero q)
    simpa [Matrix.sum_apply,Matrix.mul_apply,Matrix.single_apply,ite_and] using hqr
  have le := LinearMap.finrank_le_finrank_of_injective inj
  simpa [M4,Module.finrank_pi_fintype,Module.finrank_matrix] using le

end
end Rank38
