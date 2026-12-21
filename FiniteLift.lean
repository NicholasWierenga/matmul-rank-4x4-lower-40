module

public import FiniteValues

@[expose] public section

/-! Linear lifts of a pointwise product take only finitely many
values, even if the parameter rows form an arbitrary subset. -/
namespace High39
open MMRank Module
noncomputable section
variable {K I X : Type*} [Field K] [Finite I]
variable (M Z : Submodule K (I → K))
variable (nz : ∀ m ∈ M, ∀ z ∈ Z, m*z = 0 → m = 0 ∨ z = 0)

include nz in
theorem live_span (w : Z) (wn : w ≠ 0) :
    coordinateEvalSpan M {i | coordinateEval Z i w ≠ 0} = ⊤ := by
  let L := coordinateEvalSpan M {i | coordinateEval Z i w ≠ 0}
  have bot : L.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro m hm
    have h := (mem_coordinateEvalSpan_coannihilator _ _ _).mp hm
    have prod : m.val*w.val = 0 := by
      funext i
      rw [Pi.mul_apply,Pi.zero_apply]
      by_cases hw : w.val i = 0
      · rw [hw,mul_zero]
      rw [h i hw,zero_mul]
    exact Subtype.ext ((nz _ m.property _ w.property prod).resolve_right
      (fun e => wn (Subtype.ext e)))
  change L = ⊤
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W:=L),bot,Submodule.dualAnnihilator_bot]

omit [Finite I] in
def pull (m : X → M) : Dual K M →ₗ[K] X → K where
  toFun ℓ := ℓ ∘ m
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

include nz in
theorem finite_factors (m : X → M) (z : X → Z) (mn : ∀ x, m x ≠ 0)
    (L : M →ₗ[K] (I → K))
    (e : ∀ x : X, (m x).val * (z x).val = L (m x)) :
    (Set.range z).Finite := by
  let A := (pull M m).range
  let p := fun i => pull M m (coordinateEval M i)
  have D : Slots (Z:=Z) A p (coordinateEval Z) z := by
    refine ⟨fun i => ⟨_,rfl⟩,?_,?_⟩
    · intro i
      refine ⟨(LinearMap.proj i).comp L,?_⟩
      funext x
      exact congrFun (e x).symm i
    intro w wn
    have eq := live_span M Z nz w wn
    have h := congrArg (Submodule.map (pull M m)) eq
    rw [coordinateEvalSpan,Submodule.map_span,Set.image_image,Submodule.map_top] at h
    exact h.ge
  have active (x : X) : ∃ w ∈ A, w x ≠ 0 := by
    by_contra! h
    apply mn x
    apply Subtype.ext
    funext i
    exact h _ (D.mem i)
  exact D.finite _ _ _ _ active

end
end High39
