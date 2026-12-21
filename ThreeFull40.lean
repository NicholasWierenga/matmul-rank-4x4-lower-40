module

public import FullFour40
public import FiveThree40

@[expose] public section

/-! Four words have at least three independent full column maps. An argument for the equality case may use a three-dimensional system of minimum evaluation rank two. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.Three

theorem three_full [IsAlgClosed K] (A : Data a η S 4) (rect : RectBound K 3 33)
    (full : finrank K (fullZ a η) = 4) : 3 ≤ finrank K (planeValues a η) := by
  let _ : AddCommGroup (planeValues a η) :=
    Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  have big : finrank K (fullTable a η).range = 4 :=
    (LinearMap.finrank_range_of_inj (High39.table_inj A.win.prep)).trans full
  have df : finrank K (coordinateHyperplane η) = 3 :=
    Nat.add_right_cancel (hyper_dim _ A.win.prep.hη)
  by_contra! low
  obtain ⟨h,hn,φ,pn,z,eq⟩ := Three.rank_one_table (K:=K) (Y:=planeValues a η)
    (F:=coordinateHyperplane η) df (fullTable a η).range ((by decide : 1 ≤ 4).trans big.ge)
      (((show ∀ k : ℕ, k < 3 → 3*k ≤ 3+4 by omega) _ low).trans_eq (congrArg (3+·) big.symm))
  exact Cubic.exclude_pure A rect full.ge h hn φ pn z eq

theorem three_equal (a : Square K I) (η : V K) :
    finrank K (planeValues a η) = finrank K (fullMaps a η) :=
  le_antisymm (Three.response_to_columns a η) (columns_to_response a η)

theorem full_evaluation (pr : Prepared a η) (full : finrank K (fullZ a η) = 4)
    (u : V K) (un : u ≠ 0) : 2 ≤ finrank K (evalAt (fullMaps a η) u).range := by
  let L := coordinateOrthogonal (evalAt (fullMaps a η) u).range
  obtain ⟨v,hv⟩ := unit_row pr
  have live : Live a η v := fun i => by rw [hv];exact one_ne_zero
  have hi := occupied pr (fullZ a η) un live
    (fun _ hz => mem_conductor.mp hz _ (words_mem _ _ u))
    (fun _ hz => mem_conductor.mp hz _ (words_mem _ _ v))
    L (fun z hz x hx => blocked_matrix (fun y => hx _ ⟨⟨_,full_in hz y⟩,rfl⟩))
  unfold L at hi
  rw [full,finrank_coordinateOrthogonal,Fintype.card_fin] at hi
  exact (show ∀ m : ℕ, 4 ≤ (4-(4-m))*3 → 2 ≤ m by omega) _ hi

end
end Length39.Four

#print axioms Length39.Four.three_full
