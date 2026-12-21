module

public import FiveThree40
public import FiveMaps40
public import FiveFour40
public import FiveFullFour40
public import NoFiveFour40

@[expose] public section

/-! The two large dimensions of the length-39 case are impossible. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last High39.Planes

theorem no_five [IsAlgClosed K] (A : Data a η S 5) (rect : RectBound K 3 33) : False := by
  have lower := five_full_four A rect
  have top := A.possible.full
  have full : finrank K (fullZ a η) = 5 :=
    le_antisymm top (Nat.succ_le_of_lt (lt_of_le_of_ne lower (Ne.symm (A.no_five_four rect))))
  have cap := full_five A.win.prep A.size
  have few := no_five_three A rect full
  have big := no_five_five A rect full
  have four : finrank K (planeValues a η) = 4 := by
    exact le_antisymm (Nat.le_of_lt_succ (lt_of_le_of_ne cap big)) (Nat.lt_of_not_le few)
  exact no_five_four A rect full four (low_if_strict A rect (by omega) (by omega))

theorem Data.four [IsAlgClosed K] (A : Data a η S n) (rect : RectBound K 3 33) : n ≤ 4 := by
  have upper := A.five rect
  by_contra! bad
  have eq : n = 5 := by omega
  subst n
  exact no_five A rect

theorem all_four [IsAlgClosed K] (rect : RectBound K 3 33) : AllAtMost K I 4 :=
  fun {_ _ _ _} A => A.four rect

end
end Length39
#print axioms Length39.all_four
