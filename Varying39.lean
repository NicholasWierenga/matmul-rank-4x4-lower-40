module

public import QuietFull39
public import DoubleCap39

@[expose] public section

/-! A varying defect line at six projected dimensions would
give nonzero output on the lifted space. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last High39.Growth
variable {v : V K}


structure Varying (a : Square K I) (η : V K) (S : Set (V K)) (v : V K) : Prop
    extends Jump a η S 6 v where
  size : Fintype.card I = 39
  triples : Triples a η
  varies : finrank K (defects a η S v) ≠ 1

namespace Varying
variable [Infinite K] (A : Varying a η S v)
include A

theorem near_inner : finrank K (lifted a η S v) ≤ finrank K (inner a η S v) + 1 := by
  have sub : pool a η S ≤ inner a η S v := fun _ hx => mem_conductor.mpr
    (fun _ hm => A.prod_le (Submodule.mul_mem_mul hm hx))
  have lb := (A.near le_rfl A.varies).trans (Submodule.finrank_mono sub)
  have ub := A.upper
  omega

theorem near_sat : finrank K (lifted a η S v) ≤ finrank K (sat a η S v) + 1 :=
  A.near_inner.trans (Nat.add_le_add_right (Submodule.finrank_mono
    (show inner a η S v ≤ sat a η S v from le_mul_of_one_mem _ _ A.window.prep.h1)) 1)

theorem sixteen : finrank K (lifted a η S v) ≤ 16 :=
  A.upper.trans (Nat.add_le_add_left (A.four le_rfl) 12)

theorem constant_parts (proper : sat a η S v < lifted a η S v) (i : I) :
    High39.Last.Class a η (coordinateComponent (sat a η S v) i) := by
  have low := Submodule.finrank_lt_finrank_of_lt proper
  have hi := A.near_inner
  exact class_of_rank A.window.prep.h1 ((saturated_component_restriction_finrank_le
    (Rank344.M a η) (lifted a η S v) A.window.prep.h1 i).trans (by
      change finrank K (sat a η S v) - finrank K (inner a η S v) + 1 ≤ 1
      omega))

theorem speaks : ¬ lifted a η S v ≤ quiet a η := by
  intro q
  let E := sat a η S v
  let L := lifted a η S v
  have p := A.window.prep
  have proper : E < L := lt_of_le_not_ge sat_le (fun h =>
    quiet_not_full p A.size A.triples L base_in A.near_inner q (le_antisymm sat_le h))
  have same := A.constant_parts proper
  have few (i : I) (hi : 2 ≤ finrank K (coordinateSection K E (coordinateComponent E i))) :
      (coordinateComponent E i).ncard ≤ 4 :=
    ordinary_size p A.size (same i) (show E ≤ quiet a η from sat_le.trans q)
      (Submodule.one_le_finrank_iff.mp (by omega)) i (mem_coordinateComponent_self E i)
  have cap := lost_cap A.triples p base_in proper.le A.near_sat same few
  have sub : E ≤ enlarged a η E ⊓ (gammaOut a).ker := by
    intro x hx
    obtain ⟨r,ru⟩ := unit_row p
    have h : gammaOut a (words a η r * x) = 0 := quiet_iff.mp (q (sat_le hx)) r
    rw [ru,one_mul] at h
    exact ⟨Submodule.mem_sup_left hx,h⟩
  have tiny := Nat.lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt proper) A.sixteen
  have low := (Nat.add_le_add_left (Submodule.finrank_mono sub) 16).trans cap
  omega

end Varying
end
end Length39
#print axioms Length39.Varying.speaks
