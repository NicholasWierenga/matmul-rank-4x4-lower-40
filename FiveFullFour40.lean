module

public import SmallField40
public import FiveThreeOpen40

@[expose] public section

/-! A generic projected second conductor of dimension five has
at least four full dimensions. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Tests Length39.Projected
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g : V K}

theorem five_full_four [IsAlgClosed K] (A : Data a η S 5) (rect : RectBound K 3 33) :
    4 ≤ finrank K (fullZ a η) := by
  by_contra! low
  obtain ⟨dim,W,dw,lifts,quiet,_⟩ := FiveVar.fixed_plane rect A (Nat.le_of_lt_succ low)
  let G : FiveVar.Base a η S := ⟨A,rect,dim,W,dw,lifts,quiet⟩
  obtain ⟨T,op,ne,sub,small⟩ := five_three_open A rect G.small (by omega)
  exact FiveVar.no_small_field A (by decide) (by omega) W dw lifts T op ne sub small

end
end Length39

#print axioms Length39.five_full_four
