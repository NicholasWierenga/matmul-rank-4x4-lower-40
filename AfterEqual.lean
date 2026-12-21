module

public import AvoidCommon
public import PencilFaithful

@[expose] public section

/-! A full second conductor of dimension at least six forces
the generic projected second conductor to have dimension at least seven. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

variable {R : Test K} {n : ℕ}

theorem wide_budget [IsAlgClosed K] (rd : Ready a η J R f)
    (hr : Fintype.card I = 38) (hz : finrank K (Z3 a η J) ≤ 7)
    (cap : HighRows a η J) (free : NoBlocked a η J) :
    finrank K (D3 a η J) ≤ 1 := by
  have low := symmetric_limit (family a η J) (by simp [P3]) (by simp [V]) cap free
    (Projection44.H a η J) (joint a η J rd.core.hη)
    (pencil a η J).range (pencil_into a η J) (pencil_sym a η J rd.core.hη)
  rwa [LinearMap.finrank_range_of_inj (pencil_faithful rd hr hz)] at low

theorem at_least_seven [IsAlgClosed K] (G : Window a η S n) (hr : Fintype.card I = 38)
    (many : 6 ≤ finrank K (fullZ a η)) : 7 ≤ n := by
  by_contra! small
  obtain ⟨f,_,c,J,R,rd,_,dim,cap,free⟩ := free_chart G hr many
  have hi := wide_budget rd hr (by omega) cap free
  have fr := rd.core
  have h := (budget _ _ _ fr.hη (rows_inj _ _ fr.hR) fr.h1 fr.hnz).1
  omega

theorem after_equal [IsAlgClosed K] (a : Square K I) (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 38) :
    ∃ b : Square K I, ∃ θ T m, Maximal b θ ∧ Thin b θ ∧ Window b θ T m ∧
      6 ≤ m ∧ m ≤ 9 ∧ 3*m ≤ 12 + 2*finrank K (fullZ b θ) ∧
      3 ≤ finrank K (fullZ b θ) ∧ (m = 6 → finrank K (fullZ b θ) ≤ 5) := by
  obtain ⟨b,θ,T,m,mx,thin,G,lo,hi,h,d⟩ := Five39.six_required a hn hr
  refine ⟨b,θ,T,m,mx,thin,G,lo,hi,h,d,?_⟩
  intro eq
  by_contra! large
  have := at_least_seven G hr large
  omega

end
end High39
#print axioms High39.wide_budget
#print axioms High39.at_least_seven
#print axioms High39.after_equal
