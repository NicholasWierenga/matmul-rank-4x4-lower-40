module

public import SixFamily39

@[expose] public section

/-! A nonzero rank-one correction gives a fixed fourth map. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last DefectRatio
variable {v : V K} {D : Submodule K (Maps K)}

def FixedSix (a : Square K I) (η v : V K) : Prop :=
  ∃ D : Submodule K (Maps K), ∃ T, Family a η T 6 v ∧ (∀ f ∈ T, projectedMaps a η f ≤ D.map (restrict f)) ∧
    fullMaps a η ≤ D ∧ finrank K D = 4

namespace Family
variable [IsAlgClosed K] (A : Family a η S 6 v)
include A

theorem find_outside (C : Common a η) (three : finrank K (fullMaps a η) = 3)
    (nf : ¬ FixedSix a η v) : ∃ f ∈ S, ∃ y, restrict f (C.read y f) ∉ standard a η f := by
  let D := fullMaps a η
  have proper : D ≠ ⊤ := by
    intro h
    have d : finrank K D = 3 := three
    rw [h,finrank_top,show finrank K (Maps K) = 16 by simp [Maps,V,Module.finrank_linearMap]] at d
    contradiction
  obtain ⟨M,_,out⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr proper)
  let E := D ⊔ Submodule.span K {M}
  have dim : finrank K E = 4 := by
    unfold E D
    rw [Submodule.finrank_sup_span_singleton out,three]
  by_contra! all
  apply nf
  refine ⟨E,S,A,?_,le_sup_left,dim⟩
  intro f hf
  rw [← C.generates A.setting hf (all f hf)]
  exact Submodule.map_mono le_sup_left

theorem no_extra_six (three : finrank K (fullMaps a η) = 3) (nf : ¬ FixedSix a η v)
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
    rw [Submodule.finrank_sup_span_singleton bad,three]
  let T := S ∩ {f | f ∉ F.ker}
  have op : OpenLine K T := A.window.line.inter (outside_open F.ker)
  have ne : T.Nonempty := meet_open _ _ A.window.line (outside_open F.ker)
    A.window.live ⟨g,gn⟩
  have sub : T ⊆ S := Set.inter_subset_left
  suffices all : ∀ f ∈ T, E.map (restrict f) ≤ projectedMaps a η f by
    obtain ⟨U,u,fix⟩ := (A.narrow op ne sub).saturate (show D ≤ E from le_sup_left) dim all
    exact nf ⟨E,U,u,fun f hf => (fix f hf).ge,le_sup_left,dim⟩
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



end Family

theorem Family.transverse_six [IsAlgClosed K] (A : Family a η S 6 v)
    (three : finrank K (fullMaps a η) = 3) :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ T ⊆ S ∧
      (∀ f ∈ T, finrank K ((fullMaps a η).map (restrict f)) = 3) ∧
      ∀ f ∈ T, ∃ u, f ⬝ᵥ u = 0 ∧ Function.Injective (rowRead (fullMaps a η) u) := by
  let D := fullMaps a η
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  have dim : finrank K D = 3 := three
  have cap (u : V K) (un : u ≠ 0) : finrank K (rowRead D u).ker ≤ 1 := by
    have eq := (rowRead D u).finrank_range_add_finrank_ker
    have low : 2 ≤ finrank K (rowRead D u).range := A.two un
    rw [dim] at eq
    omega
  obtain ⟨T,op,ne,le,full⟩ := A.preserve (show fullMaps a η ≤ D from le_rfl) (dim.le.trans (by decide : (3:ℕ) ≤ 4))
  obtain ⟨U,ou,nu,hit⟩ := transverse_open D (injective_row dim cap)
  exact ⟨T ∩ U,op.inter ou,meet_open _ _ op ou ne nu,
    fun _ h => le h.1,fun f h => (full f h.1).trans dim,fun f h => hit f h.2⟩


end
end Length39.Section
