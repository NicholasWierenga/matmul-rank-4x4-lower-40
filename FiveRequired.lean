module

public import FourImpossible

@[expose] public section

/-! For a length-38 formula the generic projected second conductor
has dimension at least five. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)

variable {a η} {S : Set (V K)} {n : ℕ}

theorem Window.five [IsAlgClosed K] (G : Window a η S n)
    (hr : Fintype.card I = 38) (thin : Thin a η) : 5 ≤ n := by
  have lo := (G.bounds hr).1
  by_contra! bad
  have eq : n = 4 := by omega
  subst n
  have one := G.one hr rfl thin
  obtain ⟨F⟩ := G.fixed_factor hr rfl
  obtain ⟨B⟩ := G.incidence hr one F
  exact B.impossible G hr one

theorem five_required [IsAlgClosed K] (a : Square K I) (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 38) :
    ∃ b : Square K I, ∃ θ T m, Thin b θ ∧ Window b θ T m ∧ 5 ≤ m ∧ m ≤ 9 ∧
      3*m ≤ 12 + 2*finrank K (fullZ b θ) ∧ 2 ≤ finrank K (fullZ b θ) := by
  obtain ⟨b,θ,T,m,thin,G⟩ := thin_window a hn hr
  have lo := G.five hr thin
  have high := (G.bounds hr).2
  have h := G.defect_number
  exact ⟨b,θ,T,m,thin,G,lo,high,h,by omega⟩

end
end Moving39

#print axioms Moving39.Window.five
#print axioms Moving39.five_required
#print axioms Moving39.Incidence.fixed_row
#print axioms Moving39.Incidence.impossible
