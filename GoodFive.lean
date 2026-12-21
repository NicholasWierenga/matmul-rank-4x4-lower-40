module

public import AllPlanes
public import NoCommonFive
public import NoPlaneFive

@[expose] public section

/-! Some row leaves a blocked space of dimension at most one. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

open Rank344
variable (η : V K) (J : Chart K)
variable (R : Test K) (f : V K) [IsAlgClosed K]
variable (rd : Ready a η J R f) (hr : Fintype.card I = 38) (mx : Maximal a η)
variable (safe : safeAmple (pts a η) J)
include rd hr mx safe

theorem good_at_five (hz : finrank K (Z3 a η J) = 5) :
    ∃ u, goodAt (family a η J) u := by
  have fr := rd.core
  have sum := (budget _ _ _ fr.hη (rows_inj _ _ fr.hR) fr.h1 fr.hnz).1
  have hd : 3 ≤ finrank K (D3 a η J) := by omega
  let P := sight (family a η J)
  have free (s : V K) (kill : ∀ u, P u s = 0) : s = 0 := by
    by_contra hn
    apply Five39.no_common _ _ _ _ _ rd hr mx safe (by omega) hd
      (Submodule.span K {s}) (finrank_span_singleton hn)
    intro u
    rw [Submodule.span_singleton_le_iff_mem,← sight_kernel]
    exact kill u
  by_contra bad
  have dim (u : P3 K) (un : u ≠ 0) : finrank K (P u).ker = 2 := by
    unfold P
    rw [sight_kernel]
    have high := at_most_two _ _ _ _ fr (by omega) u un
    have low : ¬ finrank K (blocked (family a η J) u) ≤ 1 := fun h => bad ⟨u,un,h⟩
    omega
  let _ : AddCommGroup (Output a η J) := LinearMap.addCommGroup
  rcases plane_alternative (T:=Output a η J) P (by simp [V]) dim free with
    ⟨Y,dy,sub⟩|⟨Y,dy,L,dl,same⟩
  · exact fixed_choice a η J R fr safe hz.ge Y dy sub
  · exact shared_plane a η J R fr safe hz.ge Y dy L dl same

end
end Five39

#print axioms Five39.good_at_five
