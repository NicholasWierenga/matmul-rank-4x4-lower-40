module

public import Restore344

@[expose] public section

/-! Charts on the quotient by a row line. -/
namespace Rect33
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (R : Submodule K (V K))

theorem chart_exists (h : finrank K R = 1) :
    ∃ D : Right (K:=K), ∃ C : Left (K:=K), C * D = 1 ∧ R = D.vecMulLinear.ker := by
  have sz : finrank K ((V K) ⧸ R) = 3 := by
    rw [Submodule.finrank_quotient,h,show finrank K (V K) = 4 by simp [V]]
  have ex := exists_quotient_matrix_chart R
  change ∃ D : Matrix (Fin 4) (Fin (finrank K ((V K) ⧸ R))) K,
    ∃ C : Matrix (Fin (finrank K ((V K) ⧸ R))) (Fin 4) K,
      C * D = 1 ∧ R ≤ D.vecMulLinear.ker at ex
  rw [sz] at ex
  obtain ⟨D,C,id,sub⟩ := ex
  refine ⟨D,C,id,Submodule.eq_of_le_of_finrank_le sub ?_⟩
  have sur : Function.Surjective D.vecMulLinear := by
    intro x
    exact ⟨x ᵥ* C,by rw [vecMulLinear_apply,vecMul_vecMul,id,vecMul_one]⟩
  have d := D.vecMulLinear.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Fintype.card_fin] at d
  rw [h]
  exact Nat.le_of_add_le_add_left d.le

def ChartData := {p : Right (K:=K) × Left (K:=K) //
  finrank K R = 1 → p.2 * p.1 = 1 ∧ R = p.1.vecMulLinear.ker}

def quotientData : ChartData R := by
  classical
  by_cases h : finrank K R = 1
  · let P := chart_exists R h
    exact ⟨⟨P.choose,P.choose_spec.choose⟩,fun _ => P.choose_spec.choose_spec⟩
  exact ⟨⟨0,0⟩, fun e => (h e).elim⟩

abbrev includeRow := (quotientData R).val.1
abbrev projectRow := (quotientData R).val.2

theorem chart_id (h : finrank K R = 1) :
    projectRow R * includeRow R = 1 ∧ R = (includeRow R).vecMulLinear.ker :=
  (quotientData R).property h

theorem chart_test (h : finrank K R = 1) (B : Left (K:=K)) (sub : B.vecMulLinear.range ≤ R) :
    B * includeRow R = 0 := by
  apply rowLinearEquiv.injective
  rw [rowLinearEquiv_apply,rowLinear_mul,map_zero]
  apply LinearMap.ext
  intro x
  rw [(chart_id R h).2] at sub
  exact LinearMap.mem_ker.mp (sub ⟨x,rfl⟩)

theorem chart_lift (h : finrank K R = 1) (B : M4 K) (sub : R ≤ B.vecMulLinear.ker) :
    includeRow R * (projectRow R * B) = B := by
  obtain ⟨id,eq⟩ := chart_id R h
  apply rowLinearEquiv.injective
  apply LinearMap.ext
  intro x
  have mem : x - (x ᵥ* includeRow R) ᵥ* projectRow R ∈ R := by
    apply eq.ge
    rw [LinearMap.mem_ker,vecMulLinear_apply,sub_vecMul,vecMul_vecMul _ (projectRow R),
      id,vecMul_one,sub_self]
  have e := LinearMap.mem_ker.mp (sub mem)
  rw [map_sub,sub_eq_zero] at e
  simp only [rowLinearEquiv_apply,vecMulLinear_apply,← vecMul_vecMul]
  exact e.symm

end
end Rect33

#print axioms Rect33.chart_lift

