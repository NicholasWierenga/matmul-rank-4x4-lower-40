module

public import Rank39

@[expose] public section

/-! At length 39 at most four labels have columns on a given
line, and at most seven on a given plane. The reflected versions
apply to rows. These bounds use only the verified 32 and 26. -/
namespace Length39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

theorem line_count [Infinite K] (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I ≤ 39) (G : Set I) (L : Submodule K (V K))
    (hL : finrank K L = 1)
    (cols : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) L) :
    G.ncard ≤ 4 := by
  obtain ⟨c,core,η,hη,hF,_⟩ := a.exists_normalized_hyperplane_with_columns hn (by decide)
  have h1 := core.one_mem
  rw [hF] at h1
  have hG : ∀ i ∈ G, ((a.rescale c).U i).transpose ∈ matricesInto (S := Fin 4) L := by
    intro i hi
    change (((c i)⁻¹ : Kˣ).val • a.U i).transpose ∈ _
    rw [transpose_smul]
    exact Submodule.smul_mem _ _ (cols i hi)
  have lo := external (a.rescale c) L G hG hL (r := 32) Rank39.rectangular_three
  have hi := (a.rescale c).supportedTests_internal_budget_of_hyperplane G η hη h1
  have cap := (a.rescale c).supportedTests_capacity L G hG
  rw [hL] at cap
  rw [Fintype.card_fin] at hi
  omega

theorem row_count [Infinite K] (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I ≤ 39) (G : Set I) (L : Submodule K (V K))
    (hL : finrank K L = 1)
    (rows : ∀ i ∈ G, a.V i ∈ matricesInto (S := Fin 4) L) :
    G.ncard ≤ 4 := by
  have hn' : a.rotate.reflect.toCoefficients.NonzeroTerms := by
    intro i
    change (a.V i).transpose ≠ 0 ∧ (a.U i).transpose ≠ 0 ∧ (a.W i).transpose ≠ 0
    exact ⟨fun h => (hn i).2.1 (transpose_injective (h.trans transpose_zero.symm)),
      fun h => (hn i).1 (transpose_injective (h.trans transpose_zero.symm)),
      fun h => (hn i).2.2 (transpose_injective (h.trans transpose_zero.symm))⟩
  exact line_count a.rotate.reflect hn' hr G L hL rows




theorem plane_count [Infinite K] (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I ≤ 39) (G : Set I) (L : Submodule K (V K))
    (hL : finrank K L = 2)
    (cols : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) L) :
    G.ncard ≤ 7 := by
  obtain ⟨c,core,η,hη,hF,_⟩ := a.exists_normalized_hyperplane_with_columns hn (by decide)
  have h1 := core.one_mem
  rw [hF] at h1
  have hG : ∀ i ∈ G, ((a.rescale c).U i).transpose ∈ matricesInto (S := Fin 4) L := by
    intro i hi
    change (((c i)⁻¹ : Kˣ).val • a.U i).transpose ∈ _
    rw [transpose_smul]
    exact Submodule.smul_mem _ _ (cols i hi)
  have lo := external (a.rescale c) L G hG hL (r := 26) at_two
  have hi := (a.rescale c).supportedTests_internal_budget_of_hyperplane G η hη h1
  have cap := (a.rescale c).supportedTests_capacity L G hG
  rw [hL] at cap
  rw [Fintype.card_fin] at hi
  omega

theorem row_plane [Infinite K] (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I ≤ 39) (G : Set I) (L : Submodule K (V K))
    (hL : finrank K L = 2)
    (rows : ∀ i ∈ G, a.V i ∈ matricesInto (S := Fin 4) L) :
    G.ncard ≤ 7 := by
  have hn' : a.rotate.reflect.toCoefficients.NonzeroTerms := by
    intro i
    change (a.V i).transpose ≠ 0 ∧ (a.U i).transpose ≠ 0 ∧ (a.W i).transpose ≠ 0
    exact ⟨fun h => (hn i).2.1 (transpose_injective (h.trans transpose_zero.symm)),
      fun h => (hn i).1 (transpose_injective (h.trans transpose_zero.symm)),
      fun h => (hn i).2.2 (transpose_injective (h.trans transpose_zero.symm))⟩
  exact plane_count a.rotate.reflect hn' hr G L hL rows




end
end Length39
