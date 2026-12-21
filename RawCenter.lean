module

public import Centers

@[expose] public section

/-! Work in the original coefficient coordinates while the
projection and its scalar normalization vary. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)


def words : V K →ₗ[K] (I → K) :=
  a.toCoefficients.alpha.comp (vecMulVecBilin K K η)

abbrev dirs (f : V K) := (coordinateHyperplane f).map (words a η)
abbrev atZ (f : V K) := conductor (B0 a η) (dirs a η f)
abbrev fullZ := conductor (B0 a η) (Rank344.M a η)

theorem words_apply (u : V K) (i : I) :
    words a η u i = u ⬝ᵥ pts a η i := Coefficients.alpha_hyperplaneInput_apply a.toCoefficients η u i

theorem words_mem (u : V K) : words a η u ∈ Rank344.M a η :=
  ⟨_,(hyperplaneInput η u).property,rfl⟩

theorem words_injective (hn : η ≠ 0) : Function.Injective (words a η) := by
  intro u v e
  exact hyperplaneInput_injective η hn (Subtype.ext (a.alpha_injective e))

theorem atZ_iff (f : V K) (z : I → K) :
    z ∈ atZ a η f ↔ ∀ u : V K, f ⬝ᵥ u = 0 → words a η u * z ∈ B0 a η := by
  rw [atZ,mem_conductor]
  constructor
  · exact fun h u hu => h _ ⟨u,hu,rfl⟩
  · rintro h _ ⟨u,hu,rfl⟩
    exact h u hu

theorem fullZ_iff (hn : η ≠ 0) (z : I → K) :
    z ∈ fullZ a η ↔ ∀ u : V K, words a η u * z ∈ B0 a η := by
  rw [fullZ,mem_conductor]
  constructor
  · exact fun h u => h _ (words_mem _ _ _)
  · rintro h _ ⟨A,hA,rfl⟩
    obtain ⟨u,hu⟩ := hyperplaneInput_surjective η hn ⟨A,hA⟩
    have hval : (hyperplaneInput η u).val = A := congrArg Subtype.val hu
    rw [← hval]
    exact h u

theorem to_atZ (f : V K) : fullZ a η ≤ atZ a η f := by
  intro z hz
  rw [atZ_iff]
  exact fun u _ => mem_conductor.mp hz _ (words_mem _ _ _)

omit [Fintype I] in
theorem chart_image (f : V K) (fn : f ≠ 0) (J : Chart K) (R : Test K)
    (hr : J*R = 1) (hf : J *ᵥ f = 0) : J.vecMulLinear.range = coordinateHyperplane f := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨u,rfl⟩
    change f ⬝ᵥ (u ᵥ* J) = 0
    rw [dotProduct_comm,← dotProduct_mulVec,hf,dotProduct_zero]
  rw [LinearMap.finrank_range_of_inj (rows_inj _ _ hr),finrank_fintype_fun_eq_card,Fintype.card_fin]
  have h := hyper_dim f fn
  omega

theorem atZ_chart (f : V K) (fn : f ≠ 0) (J : Chart K) (R : Test K)
    (hr : J*R = 1) (hf : J *ᵥ f = 0) : atZ a η f = Z3 a η J := by
  have eq : dirs a η f = M3 a η J := by
    rw [dirs,← chart_image f fn J R hr hf,← LinearMap.range_comp]
    rfl
  rw [atZ,eq]

end
end Moving39
