module

public import NoGlobal344

@[expose] public section

/-! At an eigenvalue, every conic label carrying this parameter
has its full rows in the eigenline. -/
namespace Rect33.Low.Six
open Matrix Module MMRank Projection44 Rank344 Rank39 Rank38 Square39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] {a : Rect K I} {η : V K}
local instance : AddCommGroup (coordinateHyperplane η) :=
  Submodule.addCommGroup (R:=K) (M:=V K) _
local instance : AddCommGroup (Z a η) :=
  Submodule.addCommGroup (R:=K) (M:=I → K) _
open Rect33.Orbit
namespace Chart
variable {h : Chart a η} {l : Dual K (V K)} {c : K}

structure Root (h : Chart a η) (l : Dual K (V K)) (c : K) : Prop where
  ln : l ≠ 0
  eigen : ∀ x, l (h.X x) = c * l x

def slots (h : Chart a η) (c : K) : Set I := {i | h.onConic i ∧ h.labelX i = c}

variable [IsAlgClosed K] [CharZero K] (r : Root h l c)
include r

theorem clear (g : G η) (hg : g ∈ h.R) (kill : ∀ y, l (g y) = 0) : g = 0 := by
  have d := Module.Dual.finrank_ker_add_one_of_ne_zero r.ln
  rw [show finrank K (V K) = 4 by simp [V]] at d
  have stable : Stable h.X l.ker := by
    intro x hx
    rw [LinearMap.mem_ker,r.eigen,LinearMap.mem_ker.mp hx,mul_zero]
  apply pre_clear h.missing l.ker stable (by omega) _ hg
  rintro _ ⟨y,rfl⟩
  exact kill y

theorem slot_shift (i : I) (hi : i ∈ h.slots c) :
    h.KX (restrictedRows a η i) = c • (restrictedRows a η i) := by
  rw [← hi.2]
  apply sub_eq_zero.mp
  apply clear r _ (h.in_pre i hi.1)
  intro y
  change l (h.X (restrictedRows a η i y) - h.labelX i • restrictedRows a η i y) = 0
  rw [map_sub,map_smul,r.eigen,hi.2,smul_eq_mul,sub_self]

theorem restricted_into (i : I) (hi : i ∈ h.slots c) :
    (restrictedRows a η i).range ≤ (minus h.X c).ker := by
  rintro _ ⟨y,rfl⟩
  rw [LinearMap.mem_ker,subtract,sub_eq_zero]
  exact DFunLike.congr_fun (slot_shift r i hi) y

theorem full_rows (i : I) (hi : i ∈ h.slots c) :
    a.V i ∈ matricesInto (S:=Fin 4) (minus h.X c).ker := by
  have small := (Submodule.finrank_mono (restricted_into r i hi)).trans (ray_dim h.cyc c)
  have rank := lift_one h.frame.n i small
  apply (mem_matricesInto _ _).mpr
  by_cases zero : a.V i = 0
  · rw [zero]
    simp
  have non : (restrictedRows a η i).range ≠ ⊥ :=
    fun e => h.rows_live _ zero (LinearMap.range_eq_bot.mp e)
  have sub : (restrictedRows a η i).range ≤ (a.V i).vecMulLinear.range := by
    rintro _ ⟨g,rfl⟩
    exact ⟨g.val,rfl⟩
  have lo := Submodule.one_le_finrank_iff.mpr non
  have upper : finrank K (a.V i).vecMulLinear.range ≤ 1 := by
    rw [← Matrix.mulVecLin_transpose]
    exact (Matrix.rank_transpose _).le.trans rank
  exact (Submodule.eq_of_le_of_finrank_le sub (upper.trans lo)).ge.trans (restricted_into r i hi)

theorem slots_two (hr : Fintype.card I = 32) (nz : ∀ i, a.V i ≠ 0) :
    (h.slots c).ncard ≤ 2 := by
  by_cases empty : h.slots c = ∅
  · simp [empty]
  obtain ⟨i,hi⟩ := Set.nonempty_iff_ne_empty.mpr empty
  have non : (restrictedRows a η i).range ≠ ⊥ :=
    fun e => h.rows_live _ (nz i) (LinearMap.range_eq_bot.mp e)
  have low := (Submodule.one_le_finrank_iff.mpr non).trans
    (Submodule.finrank_mono (restricted_into r i hi))
  exact second_row_line a hr _ _ (full_rows r) (le_antisymm (ray_dim h.cyc c) low)

end Chart
end
end Rect33.Low.Six
#print axioms Rect33.Low.Six.Chart.slots_two
