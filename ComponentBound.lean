module

public import TinySections

@[expose] public section

/-! The component growth theorem bounds a saturated product by
six dimensions when it grows by at most two and the ambient code
loses at most two dimensions at each nonzero multiplier. -/
namespace High39
open Module MMRank
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (M N : Submodule K (I → K))

theorem component_cost (dm : finrank K M = 4) (one : (1 : I → K) ∈ M)
    (small : Short M N)
    (growth : finrank K (M * conductor N M) ≤ finrank K (conductor N M) + 2)
    (i : I) :
    let E := M * conductor N M
    let G := coordinateComponent E i
    finrank K (coordinateSection K E G) ≤ finrank K (coordinateSection K (points M N) G) +
      2 * (finrank K (coordinateRestriction M G).range - 1) := by
  intro E G
  by_cases thin : finrank K (coordinateRestriction M G).range ≤ 1
  · have le : coordinateSection K E G ≤ coordinateSection K (points M N) G := by
      intro x hx
      by_cases xn : x = 0
      · exact xn ▸ Submodule.zero_mem _
      obtain ⟨xe,supp⟩ := mem_coordinateSection.mp hx
      have pt := isPointWord_of_supported_of_restriction_finrank_le_one M one G x xn supp thin
      exact mem_coordinateSection.mpr ⟨Submodule.subset_span ⟨mul_conductor_le M N xe,pt⟩,supp⟩
    exact (Submodule.finrank_mono le).trans (Nat.le_add_right _ _)
  have hi : finrank K (coordinateRestriction M G).range ≤ 3 := by
    have h := saturated_component_restriction_finrank_le M N one i
    exact h.trans (by omega)
  exact (section_small M N dm small E (mul_conductor_le M N) G hi).trans (by omega)

theorem small_conductor (dm : finrank K M = 4) (one : (1 : I → K) ∈ M)
    (small : Short M N) (growth : finrank K N ≤ finrank K (conductor N M) + 2) :
    finrank K (conductor N M) ≤ 6 := by
  classical
  let D := conductor N M
  let E := M * D
  let J := Set.range (coordinateComponent E)
  let _ : Fintype J := Fintype.ofFinite _
  have lo : finrank K D ≤ finrank K E := Submodule.finrank_mono (le_mul_of_one_mem _ _ one)
  have cap : finrank K E ≤ finrank K D + 2 :=
    (Submodule.finrank_mono (mul_conductor_le M N)).trans growth
  have cost := saturated_total_connectivity_cost M N one
  let part := fun c : J => coordinateSection K (points M N) c.val
  let weight := fun c : J => finrank K (coordinateRestriction M c.val).range - 1
  have sum : (∑ c : J, finrank K (coordinateSection K E c.val)) ≤
      ∑ c : J, (finrank K (part c) + 2 * weight c) := by
    apply Finset.sum_le_sum
    rintro ⟨_,i,rfl⟩ _
    exact component_cost M N dm one small cap i
  have add := coordinateSections_iSupIndep (points M N) _ (coordinateBlocks_pairwise_disjoint E)
  have sub : (⨆ c : J, part c) ≤ points M N := iSup_le (fun _ => inf_le_left)
  have upper := (Submodule.finrank_mono sub).trans (points_small M N dm small)
  rw [finrank_iSup_eq_sum_of_iSupIndep part add] at upper
  rw [sum_finrank_coordinateComponents,Finset.sum_add_distrib,← Finset.mul_sum] at sum
  change (∑ c : J, weight c) ≤ finrank K E - finrank K D at cost
  change finrank K D ≤ 6
  omega

end
end High39
