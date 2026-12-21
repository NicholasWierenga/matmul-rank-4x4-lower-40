module

public import Polar40
public import SecondAll40

@[expose] public section

/-! Three full conductor words generating six physical tests force
at least seven independent symmetric lifts. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last High39.Planes

namespace Second
attribute [local instance] remGroup famGroup

theorem delta_three [Infinite K] (A : Data a η S n)
    (rect : RectBound K 3 33) (gen : Polar.Generic a η) (pos : 1 ≤ n) :
    3 ≤ finrank K (space a η) := by
  by_contra! small
  obtain ⟨T,op,ne,peak⟩ := peak_open (delta a η)
  exact Polar.impossible A rect gen (S ∩ T) (A.win.line.inter op)
    (meet_open _ _ A.win.line op A.win.live ne)
    (fun f hf => active_polar A pos hf.1 (peak _ hf.2) (Nat.le_of_lt_succ small))

theorem seven_lifts [Infinite K] (A : Data a η S n)
    (rect : RectBound K 3 33) (gen : Polar.Generic a η) (pos : 1 ≤ n)
    (three : finrank K (Rank344.D a η) = 3) (six : finrank K (Rank344.E a η) = 6) :
    7 ≤ finrank K (prolong (Rank344.Phys a η)) := by
  have d := delta_three A rect gen pos
  have h := space_bound a η A.win.prep.hη A.size
  unfold Phys at h
  omega

end Second
end
end Length39
#print axioms Length39.Second.seven_lifts
