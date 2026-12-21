module

public import FiniteAssign
public import MissingAt

@[expose] public section

/-! Once all lifts agree, the off-hyperplane second tests agree
after cross multiplication, too. The multiplication identity then
recovers the projective row. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

theorem cross_zero (prep : Prepared a η) (six : finrank K (fullZ a η) = 6)
    (x y : lowRows a η) (e : assign a η x = assign a η y) (i : I) :
    (a.V i).vecMulLinear.range ≤
      (response a η (words a η x.val i • y.val - words a η y.val i • x.val)).ker := by
  apply missing_at prep (by omega)
  intro F
  rw [map_sub,map_smul,map_smul,map_sub,map_smul,map_smul,← assigned prep six x,
    ← assigned prep six y,e,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    Pi.mul_apply,Pi.mul_apply,mul_left_comm,sub_self]

theorem cross_matrix (prep : Prepared a η) (six : finrank K (fullZ a η) = 6)
    (x y : lowRows a η) (e : assign a η x = assign a η y) (z : fullZ a η)
    (p : V K) :
    vecMulVec (realize a η z y.val *ᵥ p) x.val = vecMulVec (realize a η z x.val *ᵥ p) y.val := by
  obtain ⟨g,hg⟩ := exists_dotProduct_eq_one _ prep.hη
  have special (v u : V K) :
      vecMulVec (realize a η z v *ᵥ p) u =
        vecMulVec (realize a η z v *ᵥ p) g * vecMulVec η u := by
    rw [mul_vecMulVec,vecMulVec_mulVec,hg,MulOpposite.op_one,one_smul]
  rw [special y.val x.val,special x.val y.val,a.exact_formula,a.exact_formula]
  apply Finset.sum_congr rfl
  intro i _
  have zero : (g ᵥ* a.V i) ᵥ* realize a η z
      (words a η x.val i • y.val - words a η y.val i • x.val) = 0 :=
    DFunLike.congr_fun (LinearMap.mem_ker.mp (cross_zero prep six x y e i ⟨g,rfl⟩)) z
  have he := congrArg (fun t => t ⬝ᵥ p) zero
  change (words a η x.val i * trace (a.V i * vecMulVec (realize a η z y.val *ᵥ p) g)) • a.W i =
    (words a η y.val i * trace (a.V i * vecMulVec (realize a η z x.val *ᵥ p) g)) • a.W i
  rw [mul_vecMulVec,mul_vecMulVec,trace_vecMulVec,trace_vecMulVec,
    dotProduct_comm _ g,dotProduct_comm _ g,dotProduct_mulVec,dotProduct_mulVec,
    dotProduct_mulVec,dotProduct_mulVec]
  congr 1
  simp only [map_sub,map_smul,vecMul_sub,vecMul_smul,sub_dotProduct,
    smul_dotProduct,smul_eq_mul,zero_dotProduct] at he
  exact sub_eq_zero.mp he

theorem same_point (prep : Prepared a η) (six : finrank K (fullZ a η) = 6)
    (x y : lowRows a η) (e : assign a η x = assign a η y) :
    x.val ∈ Submodule.span K {y.val} := by
  by_contra out
  obtain ⟨q,hq,hq'⟩ := unit_separate _ _ out
  have vanish (z : fullZ a η) : realize a η z y.val = 0 := by
    have kill (p : V K) : realize a η z y.val *ᵥ p = 0 := by
      have h := congrArg (fun A : M4 K => A *ᵥ q) (cross_matrix prep six x y e z p)
      simpa only [vecMulVec_mulVec,dotProduct_comm x.val q,dotProduct_comm y.val q,
        hq,hq',MulOpposite.op_one,MulOpposite.op_zero,one_smul,zero_smul] using h
    ext i j
    simpa using congrFun (kill (Pi.single j 1)) i
  have b := response_two prep (by omega) y.val y.property.1
  have eq : response a η y.val = 0 := by
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro z
    change v ᵥ* realize a η z y.val = 0
    rw [vanish,vecMul_zero]
  rw [eq,LinearMap.range_zero,finrank_bot] at b
  omega

end
end High39
