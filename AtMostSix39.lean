module

public import CommonExchange39

@[expose] public section

/-! Exclude the remaining seven-dimensional branch at length 39. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}


theorem Data.six [IsAlgClosed K] (A : Data a η S n) : n ≤ 6 := by
  have high := A.seven
  by_contra! low
  have e : n = 7 := by omega
  subst n
  obtain ⟨b,⟨D⟩⟩ := decomposable A
  exact D.exchange.impossible

theorem six_or_less [IsAlgClosed K] (a : Square K I) (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 39) :
    ∃ b : Square K I, ∃ θ T m, Data b θ T m ∧ Possible m (finrank K (fullZ b θ)) ∧
      m ≤ 6 := by
  obtain ⟨b,θ,T,m,A,possible⟩ := reduction a hn hr
  exact ⟨b,θ,T,m,A,possible,A.six⟩

end
end Length39
#print axioms Length39.Exchange.impossible
#print axioms Length39.Data.six
#print axioms Length39.six_or_less
