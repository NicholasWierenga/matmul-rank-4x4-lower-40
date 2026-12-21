module

public import LabelPower

@[expose] public section

/-! A pointwise multiplier of a finite-dimensional code is an
eigenvalue at every active coordinate. This gives a purely linear
finite-image result for families of coordinate factorizations. -/
namespace High39
open MMRank Module
noncomputable section
variable {K X I Z : Type*} [Field K]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]

theorem finite_multiplier (A : Submodule K (X → K)) [FiniteDimensional K A]
    (live : ∀ x, ∃ m ∈ A, m x ≠ 0) (g : X → K)
    (stable : ∀ m ∈ A, m*g ∈ A) : (Set.range g).Finite := by
  let T : End K A :=
    ((LinearMap.mulRight K g).domRestrict A).codRestrict A (fun m => stable _ m.property)
  apply (End.finite_hasEigenvalue (T.dualMap : End K (Dual K A))).subset
  rintro _ ⟨x,rfl⟩
  apply End.hasEigenvalue_iff.mpr
  have nz := (coordinateEval_ne_zero_iff A x).mpr (live x)
  apply (Submodule.ne_bot_iff _).mpr
  refine ⟨coordinateEval A x,End.mem_eigenspace_iff.mpr ?_,nz⟩
  apply LinearMap.ext
  intro m
  exact mul_comm (m.val x) (g x)

theorem finite_by_dual (z : X → Z)
    (finite : ∀ ℓ : Dual K Z, (Set.range (ℓ ∘ z)).Finite) : (Set.range z).Finite := by
  let b := Module.finBasis K Z
  let E := b.equivFun
  let p := fun i => (LinearMap.proj i).comp E.toLinearMap
  let R := fun i => Set.range (p i ∘ z)
  let f : (Set.range z) → ((i : Fin (finrank K Z)) → R i) :=
    fun w i => ⟨p i w.val,by rcases w with ⟨_,⟨x,rfl⟩⟩;exact ⟨x,rfl⟩⟩
  have inj : Function.Injective f := by
    intro w y e
    apply Subtype.ext
    apply E.injective
    funext i
    exact congrArg Subtype.val (congrFun e i)
  have small (i) : Finite (R i) := (finite (p i)).to_subtype
  exact Finite.of_injective f inj

theorem Slots.finite (A : Submodule K (X → K)) [FiniteDimensional K A]
    (m : I → X → K) (q : I → Dual K Z) (z : X → Z) (D : Slots A m q z)
    (live : ∀ x, ∃ m ∈ A, m x ≠ 0) : (Set.range z).Finite := by
  let n := finrank K Z
  have fg : A.FG := Module.Finite.iff_fg.mp inferInstance
  let _ : FiniteDimensional K (A^n : Submodule K (X → K)) := Module.Finite.of_fg (fg.pow n)
  apply finite_by_dual (K:=K) z
  intro ℓ
  apply finite_multiplier (A^n)
  · intro x
    obtain ⟨p,hp,h⟩ := live x
    refine ⟨p^n,Submodule.pow_mem_pow A hp n,?_⟩
    rw [Pi.pow_apply]
    exact pow_ne_zero n h
  intro P hp
  have h1 : (1 : X → K) ∈ A^0 := by rw [pow_zero]; exact Submodule.one_le.mp le_rfl
  have ht := D.power _ _ _ _ n 0 1 h1 (by unfold n;omega) P hp ℓ
  rwa [one_mul,zero_add] at ht

end
end High39
