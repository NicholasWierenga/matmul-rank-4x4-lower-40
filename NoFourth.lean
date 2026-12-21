module

public import ThreeMaps

@[expose] public section

/-! A family whose image modulo the full physical space has
rank at most one must vanish there if its restriction remains
physical at each good center. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}

variable {D : Submodule K (Maps K)}


namespace Setting
variable [IsAlgClosed K] (A : Setting a η S v)
include A

theorem no_extra_line (hr : Fintype.card I = 38) (one : finrank K (defects a η S v) = 1)
    (M : V K →ₗ[K] Maps K)
    (small : finrank K ((fullMaps a η).mkQ.comp M).range ≤ 1)
    (valid : ∀ f ∈ S, restrict f (M f) ∈ projectedMaps a η f) :
    ∀ g, M g ∈ fullMaps a η := by
  let D := fullMaps a η
  let F := D.mkQ.comp M
  intro g
  by_contra bad
  have gn : F g ≠ 0 := fun h => bad ((Submodule.Quotient.mk_eq_zero D).mp h)
  let E := D ⊔ Submodule.span K {M g}
  have dim : finrank K E = 4 := by
    unfold E D
    rw [Submodule.finrank_sup_span_singleton bad,A.three hr one]
  let T := S ∩ {f | f ∉ F.ker}
  have op : OpenLine K T := A.window.line.inter (outside_open F.ker)
  have ne : T.Nonempty := meet_open _ _ A.window.line (outside_open F.ker)
    A.window.live ⟨g,gn⟩
  have sub : T ⊆ S := Set.inter_subset_left
  apply (A.narrow op ne sub).no_four hr (A.narrow_one one op ne sub)
    (show D ≤ E from le_sup_left) dim
  intro f hf
  have fn : F f ≠ 0 := hf.2
  have le : Submodule.span K {F f} ≤ F.range :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨_,rfl⟩
  have eq := Submodule.eq_of_le_of_finrank_le le (small.trans_eq (finrank_span_singleton fn).symm)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (eq.ge (show F g ∈ F.range from ⟨_,rfl⟩))
  have inside : M g - c • M f ∈ D := by
    apply (Submodule.Quotient.mk_eq_zero D).mp
    change D.mkQ (M g - c • M f) = 0
    rw [map_sub,map_smul]
    exact sub_eq_zero.mpr hc.symm
  apply Submodule.map_le_iff_le_comap.mpr
  have base := Submodule.map_le_iff_le_comap.mp (mapped_full a η f)
  apply sup_le base
  apply (Submodule.span_singleton_le_iff_mem _ _).mpr
  have m : M f ∈ (projectedMaps a η f).comap (restrict f) := valid f hf.1
  exact (Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ c m)).mp (base inside)

end Setting
end
end High39.Last
