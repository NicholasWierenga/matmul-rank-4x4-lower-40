module

public import Preimages39

@[expose] public section

/-! The ten-dimensional word pool is a subspace of the conductor
of a one-dimensional extension of the base. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last DefectRatio
variable {v : V K} {D : Submodule K (Maps K)}


def poolBase (C : Common a η) := extensionBy a η (Submodule.span K {C.q})

theorem in_pool (C : Common a η) (hn : η ≠ 0) :
    C.merge.range ≤ conductor (poolBase C) (Rank344.M a η) := by
  rintro _ ⟨w,rfl⟩
  apply mem_conductor.mpr
  rintro _ ⟨B,hB,rfl⟩
  obtain ⟨u,hu⟩ := hyperplaneInput_surjective η hn ⟨B,hB⟩
  rw [← show (hyperplaneInput η u).val = B from congrArg Subtype.val hu]
  change (B0 a η).mkQ (words a η u * C.merge w) ∈ Submodule.span K {C.q}
  rw [C.merge_law]
  exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩

theorem pool_reduction (C : Common a η) (prep : Prepared a η) (dm : finrank K (Rank344.M a η) = 4) :
    Nonempty (Reduction (Rank344.M a η) (poolBase C)) := by
  let L := poolBase C
  have base : B0 a η ≤ L := by
    intro z hz
    change (B0 a η).mkQ z ∈ Submodule.span K {C.q}
    rw [show (B0 a η).mkQ z = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hz]
    exact Submodule.zero_mem _
  have near : finrank K L ≤ 13 := (extend_upper prep.hη _).trans
    (by rw [finrank_span_singleton C.nonzero])
  exact reduce _ _ dm prep.h1 (short_from_base L prep L base le_rfl near)

end
end Length39.Section
