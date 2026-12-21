module

public import ThinWindow
public import NoDouble

@[expose] public section

/-! On an open family of centers the full second conductor is
nonzero. At projected dimension four it has exactly one dimension,
with its matrices obtained from an invertible map. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)


theorem full_reduction [IsAlgClosed K] (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 38) :
    ∃ b : Square K I, ∃ θ S n, Thin b θ ∧ Window b θ S n ∧
      4 ≤ n ∧ n ≤ 9 ∧ 3*n ≤ 12 + 2*finrank K (fullZ b θ) ∧
      1 ≤ finrank K (fullZ b θ) ∧
      (n = 4 → finrank K (fullZ b θ) = 1 ∧ Nonempty (Factor b θ)) := by
  obtain ⟨b,θ,S,n,thin,G⟩ := thin_window a hn hr
  obtain ⟨lo,hi⟩ := G.bounds hr
  exact ⟨b,θ,S,n,thin,G,lo,hi,G.defect_number,Submodule.one_le_finrank_iff.mpr (G.positive hr),
    fun h => ⟨G.one hr h thin,G.fixed_factor hr h⟩⟩

end
end Moving39

#print axioms Moving39.full_reduction
#print axioms Moving39.Window.invertible
#print axioms Moving39.Window.fixed_factor
#print axioms Moving39.Window.one
