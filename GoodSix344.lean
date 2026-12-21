module

public import NoCommonSix344
public import FiveDirections

@[expose] public section

/-! A good direction exists for the six-word second conductor. -/
namespace Rect33.Low.Six
open Matrix Module MMRank Projection44 Rank344 Rank39 Rank38 Square39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable {a : Rect K I} {η : V K}

local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _

private theorem all_two [IsAlgClosed K] (n : Normal a η) (hz : finrank K (Z a η) = 6)
    (he : finrank K (E a η) = 4)
    (every : ∀ u : Three K, u ≠ 0 → finrank K (blocked (B a η) u) = 2) :
    finrank K (planeValues a η) = 2 := by
  have free (x : V K) (kill : ∀ u, normalizedRead a η u x = 0) : x = 0 := by
    by_contra xn
    apply no_line n hz he (Submodule.span K {x}) (finrank_span_singleton xn)
    intro u
    rw [Submodule.span_singleton_le_iff_mem,← response_kernel,← normalized_kernel]
    exact kill u
  have dim (u : Three K) (un : u ≠ 0) : finrank K (normalizedRead a η u).ker = 2 := by
    rw [normalized_kernel,response_kernel]
    exact every u un
  rcases plane_alternative (normalizedRead a η) (by simp [V]) dim free with
    ⟨Y,dy,sub⟩|⟨Y,dy,L,dl,same⟩
  · have le : planeValues a η ≤ Y.map (planeValues a η).subtype := by
      apply iSup_le
      intro v
      rintro _ ⟨x,rfl⟩
      exact ⟨_,sub v ⟨x,rfl⟩,rfl⟩
    have hi := Submodule.finrank_mono le
    rw [Submodule.finrank_map_subtype_eq,dy] at hi
    exact le_antisymm hi (two_low n (by omega))
  exact (no_shared_line n (by omega) Y dy L dl same).elim

theorem good [IsAlgClosed K] (n : Normal a η) (hz : finrank K (Z a η) = 6)
    (he : finrank K (E a η) = 4) :
    ∃ u, u ≠ 0 ∧ finrank K (blocked (B a η) u) ≤ 1 := by
  by_contra! bad
  have every (u : Three K) (un : u ≠ 0) : finrank K (blocked (B a η) u) = 2 :=
    le_antisymm (at_two n (by omega) u un) (bad u un)
  have d := all_two n hz he every
  apply six_no_pencil _ hz
  refine ⟨n,d,?_⟩
  intro v vn
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  have q := (normalizedRead a η v).finrank_range_add_finrank_ker
  have eq : finrank K (normalizedRead a η v).ker = 2 := by
    rw [normalized_kernel,response_kernel]
    exact every v vn
  rw [eq,show finrank K (V K) = 4 by simp [V]] at q
  omega

end
end Rect33.Low.Six
#print axioms Rect33.Low.Six.good
