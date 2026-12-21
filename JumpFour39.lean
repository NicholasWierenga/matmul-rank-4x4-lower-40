module

public import WideAxis39
public import LargeProfile39

@[expose] public section

/-! The physical column maps on a generic
projected conductor span at most four dimensions when the full
conductor is smaller. -/
namespace Length39.Projected
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last High39.Tests

variable [IsAlgClosed K]

theorem jump_at_good (G : Window a η S n) (hr : Fintype.card I = 39)
    (few : finrank K (fullZ a η) < n) (hf : f ∈ S)
    (reg : RegularOutput a f) (gen : PairFree a η f) :
    finrank K (projectedMaps a η f) ≤ 4 := by
  by_contra! high
  let P := Joint.large_profile G hr few hf high
  have d := le_antisymm P.five high
  obtain ⟨w,wn,b,bn,hb⟩ := P.some_zero d
  have bad : (rowQ a η f w).ker ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨b,hb,bn⟩
  let B : WideDrop a η S n f w := ⟨G,hr,hf,reg,P,d,wn,bad⟩
  have dim := (P.tight_at d wn bn hb).1
  rw [chartSpan,at_tests] at dim
  let U := evaluatedDual a η w.val b
  have pos : 1 ≤ finrank K (coordinateOrthogonal U) := by
    rw [finrank_coordinateOrthogonal,Fintype.card_fin,show finrank K U = 3 from dim]
  obtain ⟨p,hp,pn⟩ := (coordinateOrthogonal U).ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp pos)
  have supp := supported_at p hp
  exact pn (B.no_direction gen p
    (simple_in_core a _ p b bn ((Coefficients.mem_supportedTests _ _ _).mp supp)))

theorem jump_four (G : Window a η S n) (hr : Fintype.card I = 39)
    (few : finrank K (fullZ a η) < n) :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ T ⊆ S ∧
      ∀ f ∈ T, finrank K (projectedMaps a η f) ≤ 4 := by
  obtain ⟨U,op,ne,out⟩ := output_open G.prep.hn
  obtain ⟨L,ol,nl,gen⟩ := pair_open G.prep
  have hit := meet_open S U G.line op G.live ne
  exact ⟨(S ∩ U) ∩ L,(G.line.inter op).inter ol,
    meet_open _ _ (G.line.inter op) ol hit nl,fun _ h => h.1.1,
    fun f h => jump_at_good G hr few h.1.1 (out f h.1.2) (gen f h.2)⟩

end
end Length39.Projected
#print axioms Length39.Projected.WideDrop.no_direction
#print axioms Length39.Projected.jump_four
