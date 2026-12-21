module

public import ColumnPencil

@[expose] public section

/-! A pencil of injective maps gives a transposed pencil of
surjections. -/
namespace Square39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K : Type*} [Field K]

abbrev RowMap (K : Type*) [Field K] := V K →ₗ[K] P3 K

def transposeColumn (D : ColMap K) : RowMap K where
  toFun r := (dotProductEquiv K (Fin 3)).symm ((dotProductBilin K K r).comp D)
  map_add' := by
    intro r s
    simp only [map_add,LinearMap.add_comp]
  map_smul' := by
    intro c r
    simp only [map_smul,LinearMap.smul_comp,RingHom.id_apply]

theorem transpose_pair (D : ColMap K) (r : V K) (u : P3 K) :
    transposeColumn D r ⬝ᵥ u = r ⬝ᵥ D u :=
  DFunLike.congr_fun ((dotProductEquiv K (Fin 3)).apply_symm_apply
    ((dotProductBilin K K r).comp D)) u

theorem transpose_surj (D : ColMap K) (hi : Function.Injective D) :
    Function.Surjective (transposeColumn D) := by
  intro p
  let L := (dotProductBilin K K p).comp D.leftInverse
  let x := (dotProductEquiv K (Fin 4)).symm L
  have eq (v : V K) : x ⬝ᵥ v = L v :=
    DFunLike.congr_fun ((dotProductEquiv K (Fin 4)).apply_symm_apply L) v
  refine ⟨x,?_⟩
  apply (dotProductEquiv K (Fin 3)).injective
  apply LinearMap.ext
  intro u
  change transposeColumn D x ⬝ᵥ u = p ⬝ᵥ u
  rw [transpose_pair,eq]
  unfold L
  rw [LinearMap.comp_apply,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hi)]
  rfl

structure rowRegular (d e : RowMap K) : Prop where
  sur : Function.Surjective d
  shifts : ∀ c : K, Function.Surjective (e-c • d)

theorem transpose_regular (D E : ColMap K) (h : two_regular D E) :
    rowRegular (transposeColumn D) (transposeColumn E) := by
  have hi : Function.Injective D := by simpa using h 1 0 (Or.inl one_ne_zero)
  refine ⟨transpose_surj D hi,?_⟩
  intro c
  have eq : transposeColumn E - c • transposeColumn D =
      transposeColumn ((-c) • D + (1 : K) • E) := by
    apply LinearMap.ext
    intro r
    apply (dotProductEquiv K (Fin 3)).injective
    apply LinearMap.ext
    intro u
    change ((transposeColumn E - c • transposeColumn D) r) ⬝ᵥ u =
      transposeColumn ((-c) • D + (1 : K) • E) r ⬝ᵥ u
    rw [LinearMap.sub_apply,LinearMap.smul_apply,sub_dotProduct,smul_dotProduct,
      transpose_pair,transpose_pair,transpose_pair,one_smul,
      LinearMap.add_apply,LinearMap.smul_apply,dotProduct_add,dotProduct_smul]
    simp only [smul_eq_mul]
    ring
  rw [eq]
  exact transpose_surj _ (h _ _ (Or.inr one_ne_zero))

end
end Square39
