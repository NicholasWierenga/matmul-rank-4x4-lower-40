module

public import PencilRestriction

@[expose] public section

/-! A crossed rank sum on any row subspace in the middle slot. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)


abbrev rowImage (i : I) (W : Submodule K (V K)) := W.map (a.V i).vecMulLinear
abbrev rowRank (i : I) := finrank K (a.V i).vecMulLinear.range
abbrev rowKernel (i : I) := (a.V i).vecMulLinear.ker

theorem crossed (W : Submodule K (V K)) :
    16 * finrank K W ≤ ∑ i, finrank K (rowImage a i W) := by
  classical
  let ι := Fin (finrank K W)
  let b := Module.finBasis K W
  let r : ι → V K := fun j => (b j).val
  have ind : LinearIndependent K r := b.linearIndependent.map' W.subtype W.ker_subtype
  let T (i : I) : (ι → M4 K) →ₗ[K] V K :=
    ∑ j : ι, (((LinearMap.proj i).comp (a.toCoefficients.gamma.comp
      (LinearMap.proj j)))).smulRight (r j ᵥ* a.V i)
  have read (i : I) (C : ι → M4 K) :
      T i C = ∑ j : ι, trace (a.W i * C j) • (r j ᵥ* a.V i) := by
    simp [T,LinearMap.sum_apply,Coefficients.gamma,traceCoordinates]
  have mem (i : I) (C : ι → M4 K) : T i C ∈ rowImage a i W := by
    rw [read]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ ⟨_,(b j).property,rfl⟩)
  let g : (ι → M4 K) →ₗ[K] ((i : I) → rowImage a i W) :=
    LinearMap.pi fun i => (T i).codRestrict _ (mem i)
  have inj : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro C hc
    have zero (x : V K) : (∑ j, C j * vecMulVec x (r j)) = 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun j _ =>
        a.rotate.exact_formula (vecMulVec x (r j)) (C j)) ?_
      simp only [Coefficients.evaluate]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      rw [← Finset.sum_smul]
      have e : T i C = 0 := congrArg Subtype.val (congrFun hc i)
      have h := congrArg (fun v : V K => v ⬝ᵥ x) e
      rw [read] at h
      simp only [sum_dotProduct,smul_dotProduct,smul_eq_mul,zero_dotProduct,← dotProduct_mulVec] at h
      change (∑ j, trace (a.V i * vecMulVec x (r j)) * trace (a.W i * C j)) • a.U i = 0
      simp_rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm (a.V i *ᵥ x),mul_comm _ (trace _)]
      rw [h,zero_smul]
    ext j l k
    let x : V K := Pi.single k 1
    have h : ∑ i : ι, (C i *ᵥ x) l • r i = 0 := by
      funext s
      have eq := congrArg (fun M : M4 K => M l s) (zero x)
      simp_rw [mul_vecMulVec] at eq
      simpa only [Matrix.sum_apply,vecMulVec,Matrix.of_apply,
        Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.zero_apply,Pi.zero_apply] using eq
    have y := Fintype.linearIndependent_iff.mp ind (fun i => (C i *ᵥ x) l) h j
    simpa [x] using y
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype] at le
  simpa [ι,M4,Module.finrank_pi_fintype,Module.finrank_matrix,mul_comm] using le

end
end Moving39
