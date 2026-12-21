module

public import Triad344

@[expose] public section

/-! A two-space cannot meet each of three independent column modules.
Reading the three coordinate rows recovers the coefficient of each
nonzero vector chosen in one of the intersections. -/
namespace Rect33.Eighteen
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] {a : Rect K I} {η : V K}


theorem meets (U W F : Submodule K (Left (K:=K))) (d : finrank K W ≤ 3)
    (f : finrank K F = 4) (sub : F ≤ U ⊔ W) :
    F ⊓ U ≠ ⊥ := by
  intro z
  have e := Submodule.finrank_sup_add_finrank_inf_eq F U
  have h := Submodule.finrank_sup_add_finrank_inf_eq U W
  have le := Submodule.finrank_mono (show F ⊔ U ≤ U ⊔ W from sup_le sub le_sup_left)
  rw [z,finrank_bot] at e
  omega

theorem axes_big (E : Basis3 K) (U : Submodule K (Left (K:=K)))
    (hit : ∀ j, fixedColumnSpace (Q:=Fin 4) (axis E j) ⊓ U ≠ ⊥) :
    3 ≤ finrank K U := by
  have ex (j : Fin 3) : ∃ y : V K, y ≠ 0 ∧ vecMulVec (axis E j) y ∈ U := by
    obtain ⟨A,⟨⟨y,hy⟩,mem⟩,an⟩ := (Submodule.ne_bot_iff _).mp (hit j)
    change vecMulVec (axis E j) y = A at hy
    subst A
    exact ⟨y,fun e => an ((outerProduct_eq_zero_iff _ _).mpr (.inr e)),mem⟩
  choose y yn mem using ex
  let X := fun j => vecMulVec (axis E j) (y j)
  let F := Fintype.linearCombination K X
  have inj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    funext i
    let f : Left (K:=K) →ₗ[K] V K := vecMulBilin K K (E i)
    have e := congrArg f hc
    have row (j) : f (X j) = if i = j then y j else 0 := by
      change E i ᵥ* vecMulVec (axis E j) (y j) = _
      rw [vecMul_vecMulVec,axis_test]
      split <;> simp
    change f (Fintype.linearCombination K X c) = f 0 at e
    rw [Fintype.linearCombination_apply,map_sum,map_zero] at e
    simp [map_smul,row,smul_ite] at e
    exact e.resolve_right (yn i)
  have sub : F.range ≤ U := by
    rw [show F = Fintype.linearCombination K X from rfl,Fintype.range_linearCombination]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact mem j
  have lo := Submodule.finrank_mono sub
  rwa [LinearMap.finrank_range_of_inj inj,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at lo

end
end Rect33.Eighteen

#print axioms Rect33.Eighteen.axes_big

