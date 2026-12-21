module

public import NoDual26
public import NoDual27
public import ExactSix40
public import FreeLow40
public import SixRow40

@[expose] public section

/-! Completion of the six-dimensional branch. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last High39.Planes


theorem value_pos (p : Prepared a η) (high : 4 ≤ finrank K (fullZ a η)) :
    0 < finrank K (planeValues a η) := by
  obtain ⟨v,vn⟩ := exists_ne (0 : V K)
  exact (by decide : 0 < 2).trans_le ((response_two p high v vn).trans
    (Submodule.finrank_mono (le_iSup (fun u => (response a η u).range) v)))

theorem low_if_strict [IsAlgClosed K] (A : Data a η S n) (rect : RectBound K 3 33)
    (high : 4 ≤ finrank K (fullZ a η))
    (lt : finrank K (planeValues a η) < finrank K (fullZ a η)) :
    finrank K (dualTest a η).range ≤ 25 := by
  have pos := value_pos A.win.prep high
  have cap := dual27 (a:=a) A.win.prep.hη A.size
  have h := no_dual_27 A rect pos lt.le
  have g := no_dual_26 A rect pos lt
  have u : finrank K (dualTest a η).range ≤ 26 :=
    Nat.le_of_lt_succ (lt_of_le_of_ne cap h)
  exact Nat.le_of_lt_succ (lt_of_le_of_ne u g)

theorem no_six [IsAlgClosed K] (A : Data a η S 6) (rect : RectBound K 3 33) : False := by
  have full := A.exact_six
  have upper := full_five A.win.prep A.size
  have low := low_if_strict A rect (by omega) (by omega)
  exact low_has_exception A rect low (six_ranks A rect full (six_four A full low) low)

theorem Data.five [IsAlgClosed K] (A : Data a η S n) (rect : RectBound K 3 33) : n ≤ 5 := by
  have h := A.six
  by_contra! high
  have e : n = 6 := by omega
  subst n
  exact no_six A rect

end
end Length39
#print axioms Length39.Data.five
