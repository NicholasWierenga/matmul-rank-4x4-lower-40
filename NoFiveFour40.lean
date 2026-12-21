module

public import ChartStrand40
public import FiveThreeOpen40

@[expose] public section

/-! Elimination of a jump from four full second words to
five projected ones. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Projected Length39.Section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)}

theorem Data.no_five_four [IsAlgClosed K] (A : Data a η S 5) (rect : RectBound K 3 33)
    (four : finrank K (fullZ a η) = 4) : False := by
  obtain ⟨T,op,ne,sub,small⟩ := FiveJump.chart_twenty_five A rect four
  let B : Data a η T 5 := ⟨A.size,A.max,A.thin,A.triples,shrink A.win op ne sub⟩
  obtain ⟨U,ou,nu,su,cap⟩ := five_three_open_of_charts B rect small
    (fun f hf _ _ _ rd => FiveJump.positive_first B hf rd) (by omega)
  exact FiveJump.no_three ⟨A.size,A.max,A.thin,A.triples,shrink B.win ou nu su⟩ rect four cap

end Length39
#print axioms Length39.Data.no_five_four
