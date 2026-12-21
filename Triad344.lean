module

public import RowBasis344
public import RowPlane344

@[expose] public section

/-! Three missing directions in a common argument plane.
Each simple test is supported by labels vanishing at that direction. -/
namespace Rect33.Eighteen
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] {a : Rect K I} {η : V K}

abbrev Basis3 (K : Type*) [Field K] := Basis (Fin 3) K (Three K)
def axis (E : Basis3 K) (j : Fin 3) :=
  (dotProductEquiv K (Fin 3)).symm (E.coord j)

theorem dot_axis (E : Basis3 K) (j : Fin 3) (p : Three K) :
    axis E j ⬝ᵥ p = E.coord j p :=
  DFunLike.congr_fun ((dotProductEquiv K (Fin 3)).apply_symm_apply (E.coord j)) p

theorem axis_test (E : Basis3 K) (j k : Fin 3) :
    E k ⬝ᵥ axis E j = if k = j then 1 else 0 := by
  rw [dotProduct_comm,dot_axis]
  by_cases e : k = j
  · simp [e]
  simp [e]

theorem axis_nonzero (E : Basis3 K) (j : Fin 3) : axis E j ≠ 0 := by
  intro h
  have e := axis_test E j j
  simp [h] at e

abbrev group (a : Rect K I) (E : Basis3 K) (b : V K) (j : Fin 3) :=
  support a (vecMulVec (axis E j) b)

abbrev dark (a : Rect K I) (η : V K) (H : Submodule K (Three K)) :=
  {i | ∀ v ∈ H, rectWord a η v i = 0}

structure Triad (a : Rect K I) (η : V K) (H : Submodule K (Three K))
    (b : V K) (E : Basis3 K) where
  bn : b ≠ 0
  dh : finrank K H = 2
  kill : ∀ v ∈ H, response a η v b = 0
  v : Fin 3 → Three K
  vn : ∀ j, v j ≠ 0
  hv : ∀ j, v j ∈ H
  miss : ∀ j, ∀ i ∈ group a E b j, rectWord a η (v j) i = 0

theorem triad [IsAlgClosed K] (hr : Fintype.card I = 32) (n : Normal a η)
    (z : 7 ≤ finrank K (Z a η)) (four : finrank K (planeValues a η) = 4)
    (dim : finrank K (dualTest a η).range = 18) :
    ∃ H b E, Nonempty (Triad a η H b E) := by
  obtain ⟨b,H,bn,dh,kill⟩ := row_plane hr n z four dim
  obtain ⟨r,_,bij⟩ := bijective_rows H b dh bn kill hr n z four dim
  obtain ⟨E,data⟩ := label_basis a η H b r bij
  choose pick hp using data
  have ex (j : Fin 3) : ∃ v : H, v ≠ 0 ∧ labelForm a η (pick j) v.val = 0 := by
    let L := (labelForm a η (pick j)).domRestrict H
    obtain ⟨v,hv,ne⟩ := L.ker.ne_bot_iff.mp (LinearMap.ker_ne_bot_of_finrank_lt
      (show finrank K K < finrank K H by rw [finrank_self,dh];decide))
    exact ⟨v,ne,hv⟩
  choose v vn hv using ex
  refine ⟨H,b,E,⟨⟨bn,dh,kill,fun j => (v j).val,fun j h => vn j (Subtype.ext h),
    fun j => (v j).property,?_⟩⟩⟩
  intro j i hi
  have h := entry_determined a η H b r bij E pick hp j (v j) (hv j) i
  rw [entry_value,map_smul,smul_eq_mul,label_eval] at h
  apply (mul_eq_zero.mp h).resolve_right
  intro van
  apply hi
  rw [gamma_at,dot_axis]
  exact van

end
end Rect33.Eighteen

#print axioms Rect33.Eighteen.triad

