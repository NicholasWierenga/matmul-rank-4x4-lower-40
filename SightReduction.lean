module

public import ProjectionShape

@[expose] public section

/-! Summary of the projected reductions at length 38. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

open Rank38 Rank344

structure Narrow (η : V K) (J : Chart K) : Prop where
  first : 4 ≤ finrank K (D3 a η J)
  rows : 5 ≤ finrank K (projected a η J)
  extra : 29 ≤ finrank K (restricted a η J)
  blocked : ∀ u, u ≠ 0 → finrank K (Rank344.blocked (family a η J) u) = 2
  plane : ∃ Y, sightPlane a η J Y

theorem at_four [IsAlgClosed K] (η : V K) (J : Chart K) (R : Test K) (f : V K)
    (rd : Ready a η J R f) (hr : Fintype.card I = 38)
    (safe : safeAmple (pts a η) J) (hz : finrank K (Z3 a η J) = 4) :
    Narrow a η J := by
  have fr := rd.core
  have sum := (budget a η J fr.hη (rows_inj J R fr.hR) fr.h1 fr.hnz).1
  have hd : 4 ≤ finrank K (D3 a η J) := by omega
  have loss := no_plane_four a η J R f rd hr hz.le
  have five := five_projected _ _ _ _ _ rd hr safe hz.ge hd loss
  refine ⟨hd,five,?_,blocked_two _ _ _ _ _ rd hr safe hz.ge hd loss,
    projection_shape _ _ _ _ _ rd hr safe hz.ge hd loss⟩
  have h := projected_strict a η J fr.hη fr.hreg R fr.hR fr.hnz
  omega

theorem sight_reduction [IsAlgClosed K] (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 38) :
    ∃ b : Square K I, ∃ η J R f, Ready b η J R f ∧ safeAmple (pts b η) J ∧
      4 ≤ finrank K (Z3 b η J) ∧ finrank K (Z3 b η J) ≤ 9 ∧
      (finrank K (Z3 b η J) = 4 → Narrow b η J) := by
  obtain ⟨b,η,J,R,f,rd,safe⟩ := ample_ready a hn
  have lo := at_least_four b η J R f rd hr
  have hi := common_limit _ _ _ _ rd.core safe (by omega) ⊥ (fun _ => bot_le)
  rw [finrank_bot] at hi
  exact ⟨b,η,J,R,f,rd,safe,lo,by omega,at_four _ _ _ _ _ rd hr safe⟩

end
end Square39

#print axioms Square39.sight_reduction
