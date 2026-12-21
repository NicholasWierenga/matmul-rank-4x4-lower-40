module

public import Located
public import MaxWindow

@[expose] public section

/-! For a hypothetical formula with 38 products the full second
conductor must have dimension at least four whenever the generic
projected second conductor has dimension five. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}

variable {S : Set (V K)}

theorem four_full [IsAlgClosed K] (G : Window a η S 5) (hr : Fintype.card I = 38)
    (mx : Maximal a η) : 4 ≤ finrank K (fullZ a η) := by
  obtain ⟨f,hf⟩ := G.live
  obtain ⟨D⟩ := locate G hr mx hf
  obtain ⟨s,sn,hs,cap⟩ := D.small_pair G.prep
  have lo := pair_lower G hf _ _ D.rn sn (D.orth _) hs
  omega

theorem first_cases [IsAlgClosed K] (a : Square K I) (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 38) :
    ∃ b : Square K I, ∃ θ T m, Maximal b θ ∧ Thin b θ ∧ Window b θ T m ∧
      5 ≤ m ∧ m ≤ 9 ∧ 3*m ≤ 12 + 2*finrank K (fullZ b θ) ∧
      3 ≤ finrank K (fullZ b θ) ∧ (m = 5 → 4 ≤ finrank K (fullZ b θ)) := by
  obtain ⟨b,θ,T,m,mx,thin,G⟩ := best_window a hn hr
  have lo := G.five hr thin
  have high := (G.bounds hr).2
  have h := G.defect_number
  have base : m = 5 → 4 ≤ finrank K (fullZ b θ) := fun e => four_full (e ▸ G) hr mx
  exact ⟨b,θ,T,m,mx,thin,G,lo,high,h,by omega,base⟩

end
end Five39

#print axioms Five39.Corner.fill
#print axioms Five39.Corner.small
#print axioms Five39.four_full
#print axioms Five39.first_cases
