module

public import PointEnd40

@[expose] public section

/-! With three full words and three fixed column maps, a projected fourth word must have a genuinely varying defect. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.Section
variable {D : Submodule K (Maps K)}

theorem no_common_section [IsAlgClosed K] (A : FixedCharts a η S D)
    (three : finrank K (fullZ a η) = 3) (C : Common a η) : False := by
  obtain ⟨R⟩ := A.representation C
  exact fixed_rep_impossible A.base.data.win.prep three A.dim R

theorem must_vary [IsAlgClosed K] (A : FixedCharts a η S D)
    (B : Jump a η S 4 v) : 2 ≤ finrank K (defects a η S v) := by
  by_contra! low
  have pos := B.positive
  have three : finrank K (fullZ a η) = 3 := Nat.add_right_cancel B.core
  obtain ⟨C⟩ := section_of_one B (show finrank K (defects a η S v) = 1 by omega)
  exact no_common_section A three C

theorem fixed_three [IsAlgClosed K] (A : FieldData a η S)
    (full : finrank K (fullZ a η) = 3) (three : finrank K (fullMaps a η) = 3) :
    ∃ T : Set (V K), ∃ v, FixedCharts a η T (fullMaps a η) ∧ Jump a η T 4 v ∧
      2 ≤ finrank K (defects a η T v) := by
  obtain ⟨U,B⟩ := A.stabilize le_rfl three (fun f _ => mapped_full a η f)
  obtain ⟨f,hf⟩ := B.base.data.win.live
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ (B.base.data.win.center f hf).1
  let T := U ∩ {x | x ∉ coordinateHyperplane v}
  have ft : f ∈ T := ⟨hf,fun z => zero_ne_one ((show v ⬝ᵥ f = 0 from z).symm.trans hv)⟩
  have P : FixedCharts a η T (fullMaps a η) :=
    ⟨B.base.shrink_to (B.base.data.win.line.inter (outside_open _)) ⟨_,ft⟩ Set.inter_subset_left,
      fun _ h => B.fixed _ h.1,le_rfl,three,fun _ h => B.exact_dim _ h.1⟩
  have J : Jump a η T 4 v :=
    ⟨P.base.data.win,by rw [full],fun x h e => h.2 ((dotProduct_comm v x).trans e)⟩
  exact ⟨T,v,P,J,must_vary P J⟩

end
end Length39.Four

#print axioms Length39.Four.fixed_three
