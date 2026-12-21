module

public import Crossing

@[expose] public section

/-! Six evaluation directions suffice for a contradiction. The image
at the crossing of directions 0 and 1 contains the image lines for
directions 2 through 5. Pulling back by row 0 produces a subspace
of dimension at most four containing directions 0,2,3,4,5. Evaluating
that subspace at the crossing of 0 and 2 gives a two-dimensional
kernel and at least three independent images. -/
namespace Rank38
open MMRank Module Projection44 Rank344
noncomputable section
variable {K X U S F Z : Type*} [Field K]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup S] [Module K S] [FiniteDimensional K S]
  [AddCommGroup F] [Module K F] [AddCommGroup Z] [Module K Z]

variable {B : Z →ₗ[K] U →ₗ[K] S →ₗ[K] F} {M : U →ₗ[K] X →ₗ[K] S}
variable (m : Model B M) (d : Directions B M)
include m d


theorem six_directions : False := by
  obtain ⟨w,_,_,_,hk,other⟩ := crossing m d 0 1 (by decide)
  let W := (M w).range
  have dim : finrank K W = 3 := by
    have h := (M w).finrank_range_add_finrank_ker
    rw [hk,pair_dimension d 0 1 (by decide),five B M m] at h
    unfold W
    omega
  let P := W.comap (M (d.u 0))
  have proper : P ≠ ⊤ := by
    intro hp
    have eq : W = ⊤ := by
      apply top_unique
      intro y _
      obtain ⟨x,rfl⟩ := (good_kernel B M m _ (d.good 0)).2 y
      exact (show x ∈ P by rw [hp]; trivial)
    rw [eq,finrank_top,m.sd] at dim
    contradiction
  have small : finrank K P ≤ 4 := by
    have h1 := P.finrank_le
    have h2 : finrank K P ≠ finrank K X := fun eq => proper (Submodule.eq_top_of_finrank_eq eq)
    rw [five B M m] at h1 h2
    omega
  have mem (k : ℕ) (hk : k ≠ 1) : d.x k ∈ P := by
    change M (d.u 0) (d.x k) ∈ W
    by_cases h : k = 0
    · rw [h,d.same]; exact W.zero_mem
    have sub : (M.flip (d.x k)).range ≤ W :=
      (image_single m d k w (other _ h hk)).symm.le.trans
        ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨d.x k,rfl⟩)
    exact sub ⟨d.u 0,rfl⟩
  obtain ⟨v,_,_,_,hker,rest⟩ := crossing m d 0 2 (by decide)
  have sub : (M v).ker ≤ P := by
    rw [hker]
    exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem _ (by decide)))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem _ (by decide)))
  let T := (M v).domRestrict P
  have ker : T.ker.map P.subtype = (M v).ker := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x,sub hx⟩,hx,rfl⟩
  have kt : finrank K T.ker = 2 := by
    rw [← Submodule.finrank_map_subtype_eq P T.ker,ker,hker,pair_dimension d 0 2 (by decide)]
  have im (i : ℕ) (hi : i ≠ 1) : M v (d.x i) ∈ T.range := ⟨⟨_,mem i hi⟩,rfl⟩
  have three := independent_three_images m d 3 4 5 (by decide) (by decide) (by decide) v
    (rest _ (by decide) (by decide)) (rest _ (by decide) (by decide)) (rest _ (by decide) (by decide))
    T.range (im _ (by decide)) (im _ (by decide)) (im _ (by decide))
  have sz := T.finrank_range_add_finrank_ker
  omega

omit d in
theorem model_impossible [Infinite K] : False := by
  obtain ⟨e⟩ := directions B M m
  exact six_directions m e

end
end Rank38
