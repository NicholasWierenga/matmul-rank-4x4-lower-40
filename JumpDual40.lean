module

public import FourPatch40
public import NoDual26

@[expose] public section

/-! The jumping four-word case has full dual rank exactly twenty-six. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.Section Length39.Projected High39.Tests
structure JumpSet (a : Square K I) (η : V K) (S : Set (V K)) : Prop where
  data : Data a η S 4
  full : finrank K (fullZ a η) = 3
  good : ∀ f ∈ S, PairFree a η f ∧ RegularOutput a f ∧ finrank K (projectedMaps a η f) ≤ 4

theorem reduce_set [IsAlgClosed K] (A : Data a η S 4) (full : finrank K (fullZ a η) = 3) :
    ∃ T, JumpSet a η T := by
  obtain ⟨T,B,_,h⟩ := main_open A full
  exact ⟨T,B,full,h⟩

namespace JumpSet
variable (A : JumpSet a η S)
include A

theorem shrink_to {T : Set (V K)} (op : OpenLine K T) (ne : T.Nonempty) (sub : T ⊆ S) :
    JumpSet a η T :=
  ⟨⟨A.data.size,A.data.max,A.data.thin,A.data.triples,shrink A.data.win op ne sub⟩,A.full,
    fun _ h => A.good _ (sub h)⟩

theorem pos : 0 < finrank K (planeValues a η) :=
  (by decide : 0 < 2).trans_le ((full_two A.data.win.prep A.data.thin
    ((by decide : 2 ≤ 3).trans A.full.ge)).trans (columns_to_response _ _))

variable [IsAlgClosed K]

theorem no_27 (rect : RectBound K 3 33)
    (eq : finrank K (dualTest a η).range = 27) : False := by
  have high : 4 ≤ finrank K (fullMaps a η) := by
    by_contra! low
    exact no_dual_27 A.data rect A.pos
      ((Three.response_to_columns _ _).trans ((Nat.le_of_lt_succ low).trans_eq A.full.symm)) eq
  obtain ⟨f,hf,four⟩ := four_attained A.data A.full high
  obtain ⟨T,op,ft,sub,v,good,more⟩ := keep_rank A.data hf (fullMaps a η)
  have B := A.shrink_to op ⟨_,ft⟩ sub
  have upper (g) (hg : g ∈ T) := (B.good _ hg).2.2
  have P : Settled a η T (fullMaps a η) := fun g hg =>
    Submodule.eq_of_le_of_finrank_le (mapped_full _ _ _) ((upper _ hg).trans (four.trans (more _ hg)))
  let J : Jump a η T 4 v := ⟨B.data.win,by rw [A.full],good⟩
  have silent := quiet_fixed rect J A.data.size P upper
  have sub : quiet a η ≤ (dualTest a η).ker := by
    intro y hy
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro u
    change rowLinearEquiv (answer a η u y) = 0
    rw [quiet_iff.mp hy u,map_zero]
  rw [full_kernel A.data.win.prep.hη A.data.size eq] at sub
  have empty : defects a η T v = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨z,hz,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (sub (silent (show words a η v * z ∈ lifted a η T v from
        ⟨z,hz,rfl⟩)))
  have h := J.positive
  rw [empty,finrank_bot] at h
  contradiction

variable [CharZero K]

theorem witness (rect : RectBound K 3 33) :
    ∃ f ∈ S, 26 ≤ finrank K (chartSpan a η f) := by
  by_contra! bad
  have low (f : V K) (hf : f ∈ S) : finrank K (projectedMaps a η f) ≤ 3 := by
    by_contra! high
    obtain ⟨gen,reg,cap⟩ := A.good _ hf
    exact (bad _ hf).not_ge (requires_twenty_six rect A.data hf gen reg (le_antisymm cap high))
  exact FieldData.no_three rect ⟨A.data,(by decide : 2 ≤ 3).trans A.full.ge,low⟩ A.full

theorem exact_dual (rect : RectBound K 3 33) : finrank K (dualTest a η).range = 26 := by
  obtain ⟨f,_,high⟩ := A.witness rect
  have cap := dual27 (a:=a) A.data.win.prep.hη A.data.size
  exact le_antisymm (Nat.le_of_lt_succ (lt_of_le_of_ne cap (A.no_27 rect)))
    (high.trans (Submodule.finrank_map_le _ _))

theorem three (rect : RectBound K 3 33) : 3 ≤ finrank K (fullMaps a η) := by
  by_contra! bad
  exact no_dual_26 A.data rect A.pos
    (((Three.response_to_columns _ _).trans_lt bad).trans_eq A.full.symm) (A.exact_dual rect)

end JumpSet

end
end Length39.Four
