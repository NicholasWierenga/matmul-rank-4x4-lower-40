module

public import Inconsistent
public import ThirdCenter
public import AtLeastTwo

@[expose] public section

/-! The full responses of the unique kernel line generate a
two-dimensional plane. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

namespace TripleRead
variable [IsAlgClosed K] (T : TripleRead a η r S)

theorem plane_dimension : finrank K T.d.range = 2 := by
  refine le_antisymm ?_ T.two
  by_contra! big
  apply T.root.inconsistent
  intro f g hf hg F G ef eg x fx gx
  by_cases out : g ∉ Submodule.span K {f}
  · exact T.compare big hf hg out F G ef eg x fx gx
  obtain ⟨h,hh,out',hx⟩ := T.root.over f hf x fx
  have sub : Submodule.span K {g} ≤ Submodule.span K {f} :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (not_not.mp out)
  obtain ⟨H,eh⟩ := T.root.locate h hh.1 hh.2
  exact (T.compare big hf hh out' F H ef eh x fx hx).trans
    (T.compare big hg hh (fun k => out' (sub k)) G H eg eh x gx hx).symm

end TripleRead

theorem three_and_two [IsAlgClosed K] (G : Window a η S 5)
    (hr : Fintype.card I = 38) (mx : Maximal a η) :
    ∃ r U, ∃ T : TripleRead a η r U,
      finrank K (response a η r).range = 3 ∧ finrank K T.d.range = 2 := by
  obtain ⟨r,U,A⟩ := anchor_exists G hr mx
  obtain ⟨T⟩ := read_three A
  exact ⟨r,U,T,A.response3,T.plane_dimension⟩

end
end Five39

#print axioms Five39.anchor_exists
#print axioms Five39.Anchor.response3
#print axioms Five39.TripleRead.plane_dimension
#print axioms Five39.three_and_two
