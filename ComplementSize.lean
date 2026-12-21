module

public import Twelve

@[expose] public section

/-! If a first-label support spans all matrices, its intersection
with the complement of any evaluated hyperplane contains at least
three distinct projected labels. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

variable (η : V K) (J : Chart K) (R : Test K) (f : V K)
variable [Infinite K] (rd : Ready a η J R f) (hr : Fintype.card I = 38)
include rd hr

theorem label_bound (G : Set I) :
    finrank K (labelsGroup a G) ≤ 2 * (evalLabel a η J '' G).ncard := by
  classical
  obtain ⟨B,hB,_,hs,hi⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K a.U) (Set.empty_subset G)
  have h := Submodule.finrank_mono (Submodule.span_le.mpr hs :
    labelsGroup a G ≤ Submodule.span K (a.U '' B))
  change finrank K (labelsGroup a G) ≤ _ at h
  rw [Set.image_eq_range,finrank_span_eq_card
    (show LinearIndependent K (fun i : B => a.U i.val) from hi),Set.fintypeCard_eq_ncard] at h
  have le := independent_labels a η J R f rd hr B hi
  have sub := Set.ncard_le_ncard (Set.image_mono (f := evalLabel a η J) hB)
  exact h.trans (le.trans (Nat.mul_le_mul_left _ sub))

theorem outside_three (mx : Maximal a η) (G : Set I) (full : labelsGroup a G = ⊤)
    (φ : V K →ₗ[K] K) (pn : φ ≠ 0) :
    3 ≤ (evalLabel a η J '' {i | i ∈ G ∧ φ (pts a η i) ≠ 0}).ncard := by
  let X := {i | φ (pts a η i) = 0}
  let Y := {i | i ∈ G ∧ φ (pts a η i) ≠ 0}
  have proper : evaluated a η X ≠ ⊤ := by
    intro h
    have sub : evaluated a η X ≤ φ.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      exact hi
    exact pn (LinearMap.ker_eq_top.mp (top_unique (h.ge.trans sub)))
  have small : ¬ 12 ≤ finrank K (labelsGroup a X) :=
    fun he => proper (twelve a rd.nonzero hr η mx X he)
  have top : labelsGroup a X ⊔ labelsGroup a Y = ⊤ := by
    apply top_unique
    rw [← full]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    by_cases h : φ (pts a η i) = 0
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i,h,rfl⟩)
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨i,⟨hi,h⟩,rfl⟩)
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (labelsGroup a X) (labelsGroup a Y)
  rw [top,finrank_top,show finrank K (M4 K) = 16 by simp [M4,finrank_matrix]] at dim
  have hi := label_bound a η J R f rd hr Y
  change 3 ≤ (evalLabel a η J '' Y).ncard
  omega

omit rd hr [Infinite K] [Fintype I] in
theorem three_outside {X : Type*} (G : Set X) (h : 3 ≤ G.ncard) :
    ∃ x ∈ G, ∃ y ∈ G, ∃ z ∈ G, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨x,hx⟩ := Set.nonempty_of_ncard_ne_zero (by omega : G.ncard ≠ 0)
  obtain ⟨y,hy,ne⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < G.ncard) x
  have le : ({x,y} : Set X).ncard ≤ 2 := by
    have e := Set.ncard_insert_le x {y}
    simpa using e
  obtain ⟨z,hz,out⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (by omega : ({x,y} : Set X).ncard < G.ncard)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at out
  exact ⟨x,hx,y,hy,z,hz,ne.symm,Ne.symm out.1,Ne.symm out.2⟩

end
end Five39
