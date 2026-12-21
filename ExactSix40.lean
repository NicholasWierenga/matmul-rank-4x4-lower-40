module

public import AvoidPlane40
public import NoEight40

@[expose] public section

/-! Exclusion of a six-dimensional projected second conductor
with five-dimensional full second conductor at length 39. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)}
open High39.Last DefectRatio
variable {D : Submodule K (Maps K)}


open Length39

theorem no_six_five [IsAlgClosed K] (A : Data a η S 6)
    (five : finrank K (fullZ a η) = 5) : False := by
  obtain ⟨D,four,C,⟨L⟩⟩ := setup_representation A five
  obtain ⟨T,v,J⟩ := make_jump A.win (by rw [five])
  obtain ⟨P⟩ := pool_reduction C A.win.prep J.dm
  have inside := in_pool C A.win.prep.hη
  have dim := L.T.finrank_range_add_finrank_ker
  have nine : finrank K (Common.Domain a η) = 9 := by
    unfold Common.Domain
    rw [Module.finrank_prod,five,show finrank K (V K) = 4 by simp [V]]
  rw [nine] at dim
  have low := L.not_nine P inside A.win.prep four
  have ne : L.T.ker ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by omega)
  obtain ⟨tiny,rigid⟩ := L.kernel P inside A.win.prep ne
  obtain ⟨i,off,wide⟩ := L.wide_off A.win.prep A.size ne
  have small := L.not_eight A.win.prep.hη rigid four i off wide
  omega

end
end Length39.Section

namespace Length39
open Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
variable {K I : Type*} [Field K] [Fintype I] [IsAlgClosed K]
variable {a : Square K I} {η : V K} {S : Set (V K)}

theorem Data.no_six_five (A : Data a η S 6)
    (five : finrank K (fullZ a η) = 5) : False :=
  Section.no_six_five A five

theorem Data.exact_six (A : Data a η S 6) : finrank K (fullZ a η) = 6 := by
  have high := A.possible.full
  have low := A.possible.six rfl
  exact le_antisymm high (Nat.succ_le_of_lt (lt_of_le_of_ne low (Ne.symm A.no_six_five)))

end Length39
#print axioms Length39.Data.no_six_five
#print axioms Length39.Data.exact_six
