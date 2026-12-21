module

public import LowEval40
public import PlanePair40

@[expose] public section

namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 SixLimit
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] {a : Square K I} {η f : V K}
variable {J : Chart K} {R : Test K}

theorem Low.big_sym (G : Low a η J R f) : 2 ≤ finrank K (SixLimit.sym (projected a η J)) := by
  have b := Submodule.finrank_mono (sym_ordinary G.rd G.fn)
  rw [SixLimit.columns_dim G.fn G.rd.hf G.rd.core.hR] at b
  exact G.maps.trans b

theorem Low.has_injection [CharZero K] [IsAlgClosed K] (G : Low a η J R f)
    (rect : RectBound K 3 33) :
    ∃ D ∈ SixLimit.sym (projected a η J), Function.Injective D := by
  obtain ⟨D,d,E,e,dn,en⟩ := Plane.choose_pair _ G.big_sym
  rcases Plane.one_injective G.eval_three (G.onto rect) d e dn en with a|a
  · exact ⟨_,d,a⟩
  exact ⟨_,e,a⟩

end
end Length39.Small
#print axioms Length39.Small.Low.has_injection
