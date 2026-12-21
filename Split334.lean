module

public import Cases334
public import MMRank.ComponentStability
public import MMRank.ConductorComponentWords

@[expose] public section

/-! When the first conductor grows by one, one active block has
multiplier rank two. All others generate an invariant subspace. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

section
variable (A N : Submodule K (I → K)) (h1 : (1 : I → K) ∈ A)
local notation "D₀" => conductor N A
local notation "E₀" => A * conductor N A

include h1 in
theorem all_other_blocks (hg : finrank K (E₀) = finrank K (D₀) + 1)
    (G : Set I) (hG : G ∈ Set.range (coordinateComponent (E₀)))
    (hr : finrank K (coordinateRestriction A G).range = 2)
    (H : Set.range (coordinateComponent (E₀))) (hne : H.val ≠ G) :
    finrank K (coordinateRestriction A H.val).range ≤ 1 := by
  classical
  let B := Set.range (coordinateComponent (E₀))
  let _ : Fintype B := Fintype.ofFinite _
  let g : B := ⟨G,hG⟩
  let L : Finset B := Finset.univ.filter (fun c : B =>
    2 ≤ finrank K (coordinateRestriction A c.val).range)
  have cap := saturated_nontrivial_components_card_le A N h1
  change L.card ≤ finrank K (E₀) - finrank K (D₀) at cap
  have d : L.card ≤ 1 := by omega
  have mem : g ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr.ge⟩
  by_contra! hi
  have hm : H ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  exact hne (congrArg Subtype.val (Finset.card_le_one.mp d H hm g mem))

include h1 in
theorem stable_complement (hg : finrank K (E₀) = finrank K (D₀) + 1)
    (G : Set I) (hG : G ∈ Set.range (coordinateComponent (E₀)))
    (hr : finrank K (coordinateRestriction A G).range = 2) :
    ∃ X : Submodule K (I → K), X ≤ (E₀) ∧ A * X = X ∧ (E₀) ≤ coordinateSection K (E₀) G ⊔ X ∧
      finrank K (E₀) ≤ finrank K (coordinateSection K (E₀) G) + finrank K X := by
  classical
  let B := {H : Set.range (coordinateComponent (E₀)) // H.val ≠ G}
  let pieces (H : B) := coordinateSection K (E₀) H.val.val
  let X := ⨆ H : B, pieces H
  have sub : X ≤ (E₀) := iSup_le fun _ _ h => (mem_coordinateSection.mp h).1
  have stable : A * X = X := by
    apply le_antisymm _ (le_mul_of_one_mem A X h1)
    apply (mul_le_iff_le_conductor A X X).mpr
    apply iSup_le
    intro H x hx
    by_cases hz : x = 0
    · rw [hz];exact Submodule.zero_mem _
    have cap := all_other_blocks A N h1 hg G hG hr H.val H.property
    have p := isPointWord_of_supported_of_restriction_finrank_le_one A h1 H.val.val x hz
      (mem_coordinateSection.mp hx).2 cap
    exact p.mem_conductor ((le_iSup pieces H) hx)
  have big : (E₀) ≤ coordinateSection K (E₀) G ⊔ X := by
    conv_lhs => rw [← (coordinateComponents_direct (E₀)).2]
    apply iSup_le
    intro H
    by_cases e : H.val = G
    · rw [e]; exact le_sup_left
    exact le_trans (le_iSup pieces (⟨H,e⟩ : B)) le_sup_right
  refine ⟨X,sub,stable,big,(Submodule.finrank_mono big).trans ?_⟩
  exact le_of_le_of_eq (Nat.le_add_right _ _)
    (Submodule.finrank_sup_add_finrank_inf_eq _ _)

include h1 in
theorem split_growth [Infinite K] (hg : finrank K (E₀) = finrank K (D₀) + 1) :
    ∃ w ∈ (D₀), ∃ X : Submodule K (I → K),
      finrank K (A.map (LinearMap.mulRight K w)) = 2 ∧
      X ≤ (E₀) ∧ A * X = X ∧ (E₀) ≤ coordinateSection K (E₀) {i | w i ≠ 0} ⊔ X ∧
      finrank K (E₀) ≤ finrank K (coordinateSection K (E₀) {i | w i ≠ 0}) + finrank K X := by
  obtain ⟨i,hi,hr⟩ := exists_restriction_two_of_growth_one A N h1 hg
  obtain ⟨w,hw,_,e⟩ := exists_conductor_word_support_component A N h1 i hi
  obtain ⟨X,hX,hx,big,hd⟩ := stable_complement A N h1 hg _ ⟨i,rfl⟩ hr
  refine ⟨w,(mem_coordinateSection.mp hw).1,X,?_,hX,hx,?_,?_⟩
  · rw [finrank_mul_word_eq_restriction,e,hr]
  · rwa [e]
  · rwa [e]

end

end
end Rank334

#print axioms Rank334.split_growth
