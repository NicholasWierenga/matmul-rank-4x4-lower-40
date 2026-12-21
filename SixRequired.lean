module

public import NoCommonScalar

@[expose] public section

/-! A hypothetical length-38 algorithm must have a generic
projected second conductor of dimension at least six. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {U : Set (V K)} {z : V K}

theorem exclude_five [IsAlgClosed K] (G : Window a η S 5)
    (hr : Fintype.card I = 38) (mx : Maximal a η) (thin : Thin a η) : False := by
  obtain ⟨p,U,A⟩ := anchor_exists G hr mx
  obtain ⟨T⟩ := read_three A
  exact T.impossible hr thin

theorem six_required [IsAlgClosed K] (a : Square K I) (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 38) :
    ∃ b : Square K I, ∃ θ T m, Maximal b θ ∧ Thin b θ ∧ Window b θ T m ∧
      6 ≤ m ∧ m ≤ 9 ∧ 3*m ≤ 12 + 2*finrank K (fullZ b θ) ∧
      3 ≤ finrank K (fullZ b θ) := by
  obtain ⟨b,θ,T,m,mx,thin,G,lo,hi,h,d,_⟩ := first_cases a hn hr
  have ne : m ≠ 5 := fun e => exclude_five (e ▸ G) hr mx thin
  exact ⟨b,θ,T,m,mx,thin,G,by omega,hi,h,d⟩

end
end Five39

#print axioms Five39.TripleRead.eight
#print axioms Five39.TripleRead.impossible
#print axioms Five39.exclude_five
#print axioms Five39.six_required
