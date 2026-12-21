module

public import Bracket
public import QuotPencil

@[expose] public section

/-! Responses on the distinguished kernel generate at least a plane. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

namespace TripleRead
variable (T : TripleRead a η r S)

theorem two [IsAlgClosed K] : 2 ≤ finrank K T.d.range := by
  by_contra! lt
  let B := T.E.domRestrict T.d.ker
  have dim := T.d.finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at dim
  exact quotient_pencil (K:=K) (X:=P3 K) (U:=T.d.ker) B T.d.range
    (fun v => T.stable_d v.val v.property)
    (fun u v => T.comm_mod u.val v.val)
    (by omega) (by simp [P3]) (Nat.le_of_lt_succ lt)
    (fun v vn => T.rank_E v.val v.property (fun h => vn (Subtype.ext h)))

end TripleRead
end
end Five39

#print axioms Five39.TripleRead.two
