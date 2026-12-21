module

public import AtMostSix39

@[expose] public section

/-! At most one component has multiplier rank two. Among
the ordinary components all large nonconstant classes share
a direction, since two column lines cannot cover eight labels. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last High39.Growth
variable {v : V K}

variable {N : Submodule K (I → K)}

theorem exception (prep : Prepared a η) (hr : Fintype.card I = 39)
    (fn : f ≠ 0) (growth : finrank K (Rank344.M a η * conductor N (Rank344.M a η)) ≤
      finrank K (conductor N (Rank344.M a η)) + 1) :
    ∃ r : V K, r ≠ 0 ∧ f ⬝ᵥ r = 0 ∧
      ∀ i, let G := coordinateComponent (Rank344.M a η * conductor N (Rank344.M a η)) i
           Class a η G ∨ ∀ j ∈ G, words a η r j = 0 := by
  classical
  let M := Rank344.M a η
  let E := M * conductor N M
  let C := Set.range (coordinateComponent E)
  let _ : Fintype C := Fintype.ofFinite C
  let D := fun c : C => finrank K (coordinateRestriction M c.val).range
  let B := Finset.univ.filter fun c : C => 2 ≤ D c
  have few : B.card ≤ 1 := (saturated_nontrivial_components_card_le M N prep.h1).trans
    (by change finrank K E - finrank K (conductor N M) ≤ 1
        change finrank K E ≤ finrank K (conductor N M) + 1 at growth
        omega)
  have pick : ∃ c : C, ∀ b ∈ B, b = c := by
    by_cases none : B = ∅
    · obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
      exact ⟨⟨_,i,rfl⟩,by simp [none]⟩
    obtain ⟨c,hc⟩ := Finset.nonempty_iff_ne_empty.mpr none
    exact ⟨c,fun _ hb => Finset.card_le_one.mp few _ hb _ hc⟩
  obtain ⟨⟨_,i,rfl⟩,only⟩ := pick
  have small : finrank K (coordinateRestriction M (coordinateComponent E i)).range ≤ 2 :=
    (saturated_component_restriction_finrank_le M N prep.h1 i).trans (by
      change finrank K E - finrank K (conductor N M) + 1 ≤ 2
      change finrank K E ≤ finrank K (conductor N M) + 1 at growth
      omega)
  obtain ⟨r,rn,zero,dead⟩ := avoiding fn _ small
  refine ⟨r,rn,zero,?_⟩
  intro j
  let c : C := ⟨_,j,rfl⟩
  by_cases low : D c ≤ 1
  · exact Or.inl (class_of_rank prep.h1 low)
  have e : coordinateComponent E j = coordinateComponent E i := congrArg Subtype.val
    (only c (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩))
  right
  change ∀ k ∈ coordinateComponent E j, words a η r k = 0
  rw [e]
  exact dead

end
end Length39
