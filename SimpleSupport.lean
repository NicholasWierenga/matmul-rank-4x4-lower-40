module

public import EigenColumn
public import PointCore

@[expose] public section

/-! A simple eigenpair tests only the labels killed by its eigenvalue. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

open Rank38
variable (η : V K) (J : Chart K) (u v : P3 K)
variable (p : rowPairs a η J u v)

theorem simple_support (pn : p ≠ 0) (c d : K) (hp : c • p.val.1+d • p.val.2 = 0)
    (r : V K) (mem : simpleRows p r ∈ (bothRows a η J u v).range) :
    r ∈ groupCore a {i | word a η J (c • u+d • v) i = 0} := by
  obtain ⟨w,hy⟩ := mem
  have hu : cu a η J u v w = vecMulVec r p.val.1 := by
    apply rowLinearEquiv.injective
    rw [rowLinearEquiv_apply,rowLinearEquiv_apply]
    apply LinearMap.ext
    intro x
    rw [Matrix.vecMulLinear_apply,Matrix.vecMulLinear_apply,vecMul_vecMulVec,dotProduct_comm]
    exact congrArg Prod.fst (congrArg Subtype.val (DFunLike.congr_fun hy x))
  have hv : cv a η J u v w = vecMulVec r p.val.2 := by
    apply rowLinearEquiv.injective
    rw [rowLinearEquiv_apply,rowLinearEquiv_apply]
    apply LinearMap.ext
    intro x
    rw [Matrix.vecMulLinear_apply,Matrix.vecMulLinear_apply,vecMul_vecMulVec,dotProduct_comm]
    exact congrArg Prod.snd (congrArg Subtype.val (DFunLike.congr_fun hy x))
  have zero : word a η J (c • u+d • v)*w.val = 0 := by
    rw [map_add,map_smul,map_smul,add_mul,smul_mul_assoc,smul_mul_assoc,
      ← gamma_u a η J u v,← gamma_v a η J u v,hu,hv,
      ← map_smul,← map_smul,← map_add,← vecMulVec_smul,← vecMulVec_smul,
      ← vecMulVec_add,hp,vecMulVec_zero,map_zero]
  have kill (i : I) (hi : i ∉ {i | word a η J (c • u+d • v) i = 0}) : w.val i = 0 :=
    (mul_eq_zero.mp (congrFun zero i)).resolve_left hi
  by_cases h : p.val.1 ≠ 0
  · apply simple_in_core _ _ _ _ h
    intro i hi
    rw [← hu,gamma_u,Pi.mul_apply,kill i hi,mul_zero]
  have n : p.val.2 ≠ 0 := fun e => pn (Subtype.ext (Prod.ext (not_not.mp h) e))
  apply simple_in_core _ _ _ _ n
  intro i hi
  rw [← hv,gamma_v,Pi.mul_apply,kill i hi,mul_zero]

end
end Square39
