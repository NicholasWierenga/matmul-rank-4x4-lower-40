module

public import PlaneContradiction40

@[expose] public section

/-! At projected dimension four and full dimension three, three fixed physical maps are impossible. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.Section Length39.Projected
variable {D : Submodule K (Maps K)}

theorem no_fixed_three [IsAlgClosed K] (rect : RectBound K 3 33) (A : FixedCharts a η S D)
    (B : Jump a η S 4 v) : False := by
  obtain ⟨T,op,ne,free⟩ := pair_open B.window.prep
  have live := meet_open _ _ B.window.line op B.window.live ne
  let C := A.base.shrink_to (B.window.line.inter op) live Set.inter_subset_left
  let E : FixedCharts a η (S ∩ T) D :=
    ⟨C,fun _ h => A.fixed _ h.1,A.sub,A.dim,fun _ h => A.exact_dim _ h.1⟩
  let F : Jump a η (S ∩ T) 4 v := ⟨C.data.win,B.core,fun _ h => B.good _ h.1⟩
  have fixed : FixedJump a η (S ∩ T) v D :=
    ⟨E,F,rect,fun _ h => free _ h.2,quiet_fixed rect F C.data.size E.fixed
      (fun x hx => (C.upper x hx).trans (by decide))⟩
  exact fixed.impossible

theorem FieldData.full_cap_two [IsAlgClosed K] (rect : RectBound K 3 33) (A : FieldData a η S)
    (full : finrank K (fullZ a η) = 3) : finrank K (fullMaps a η) ≤ 2 := by
  by_contra! bad
  obtain ⟨T,v,P,J,_⟩ := fixed_three A full (le_antisymm A.full_cap bad)
  exact no_fixed_three rect P J


end
end Length39.Four

#print axioms Length39.Four.FieldData.full_cap_two
