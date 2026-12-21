module

public import RowModel

@[expose] public section

/-! The one-dimensional evaluation kernels on good rows give
infinitely many distinct directions in the projected space. -/
namespace Rank38
open MMRank Module Projection44 Rank344
noncomputable section
variable {K X U S F Z : Type*} [Field K]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup S] [Module K S] [FiniteDimensional K S]
  [AddCommGroup F] [Module K F] [AddCommGroup Z] [Module K Z]
variable (B : Z →ₗ[K] U →ₗ[K] S →ₗ[K] F) (M : U →ₗ[K] X →ₗ[K] S)


structure Directions where
  u : ℕ → U
  x : ℕ → X
  nz : ∀ i, x i ≠ 0
  good : ∀ i, goodAt B (u i)
  same : ∀ i, M (u i) (x i) = 0
  apart : ∀ i j, i ≠ j → M (u i) (x j) ≠ 0

variable (m : Model B M)
include m

theorem directions [Infinite K] : Nonempty (Directions B M) := by
  let L : Set (Submodule K X) := {P | ∃ u, goodAt B u ∧ P = (M u).ker}
  have low (P : L) : finrank K P.val = 1 := by
    obtain ⟨u,h,e⟩ := P.property
    exact e.symm ▸ (good_kernel B M m u h).1
  have gen (P : L) : ∃ x ∈ P.val, x ≠ 0 := by
    apply P.val.ne_bot_iff.mp
    intro he
    have h := low P
    rw [he,finrank_bot] at h
    contradiction
  choose g hg gn using gen
  have inf : L.Infinite := by
    intro h
    let _ := h.fintype
    have proper (P : L) : (M.flip (g P)).ker ≠ ⊤ := fun he =>
      gn P (m.inj ((LinearMap.ker_eq_top.mp he).trans (map_zero _).symm))
    obtain ⟨u,hu,ha⟩ := avoid B M m _ proper
    let P : L := ⟨(M u).ker,u,hu,rfl⟩
    exact ha P (hg P)
  let F := Set.Infinite.natEmbedding L inf
  choose u hu he using fun i : ℕ => (F i).property
  refine ⟨⟨u,fun i => g (F i),fun i => gn _,hu,?_,?_⟩⟩
  · intro i
    exact LinearMap.mem_ker.mp ((he i) ▸ hg (F i) : g (F i) ∈ (M (u i)).ker)
  · intro i j hne hz
    have hji : g (F j) ∈ (F i).val := by
      rw [he]
      exact LinearMap.mem_ker.mpr hz
    have eq (P : L) (hm : g (F j) ∈ P.val) : Submodule.span K {g (F j)} = P.val :=
      Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hm)
        (by rw [low,finrank_span_singleton (gn _)])
    exact hne (F.injective (Subtype.ext ((eq _ hji).symm.trans (eq _ (hg _)))))

end
end Rank38
