module

public import TwoFixed40

@[expose] public section

/-! At two full dimensions the column space must have dimension two. Any nonzero correction of rank one would supply a fixed third map. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open DefectRatio Length39.Section
namespace FieldData

variable [IsAlgClosed K] (A : FieldData a η S) (P : Twins a η)
include A P

theorem two_maps : finrank K (fullMaps a η) = 2 := by
  have low := A.lower
  have high := A.full_cap
  by_contra ne
  have three : finrank K (fullMaps a η) = 3 := by omega
  obtain ⟨T,B⟩ := A.stabilize le_rfl three (fun f _ => mapped_full a η f)
  exact fixed_impossible P B

theorem no_extra_line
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
  have dim : finrank K E = 3 := by
    unfold E D
    rw [Submodule.finrank_sup_span_singleton bad,A.two_maps P]
  let T := S ∩ {f | f ∉ F.ker}
  have op : OpenLine K T := A.data.win.line.inter (outside_open F.ker)
  have ne : T.Nonempty := meet_open _ _ A.data.win.line (outside_open F.ker)
    A.data.win.live ⟨g,gn⟩
  have sub : T ⊆ S := Set.inter_subset_left
  suffices all : ∀ f ∈ T, E.map (restrict f) ≤ projectedMaps a η f by
    obtain ⟨U,F⟩ := (A.shrink_to op ne sub).stabilize (show D ≤ E from le_sup_left) dim all
    exact fixed_impossible P F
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




theorem transverse :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ T ⊆ S ∧
      (∀ f ∈ T, finrank K (standard a η f) = 2) ∧
      ∀ f ∈ T, ∃ u, f ⬝ᵥ u = 0 ∧ Function.Injective (rowRead (fullMaps a η) u) := by
  let D := fullMaps a η
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  have dim : finrank K D = 2 := A.two_maps P
  obtain ⟨u,hu⟩ := some_eval (D:=D) dim.ge (dim.le.trans (by decide : (2:ℕ) ≤ 3))
    (fun _ hn => A.one hn)
  have hi : Function.Injective (rowRead D u) := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    exact (show ∀ x y z : ℕ, x+y=z → 2≤x → z=2 → y=0 by omega)
      _ _ _ (rowRead D u).finrank_range_add_finrank_ker hu dim
  obtain ⟨T,op,ne,le,full⟩ := A.preserve (show fullMaps a η ≤ D from le_rfl)
    (dim.le.trans (by decide : (2:ℕ) ≤ 3))
  obtain ⟨U,ou,nu,hit⟩ := transverse_open D ⟨u,hi⟩
  exact ⟨T ∩ U,op.inter ou,meet_open _ _ op ou ne nu,
    fun _ h => le h.1,fun f h => (full f h.1).trans dim,fun f h => hit f h.2⟩

variable (C : Common a η)
omit P [IsAlgClosed K] in
theorem linked
    (hf : f ∈ S) (dim : finrank K (standard a η f) = 2) (y z : V K) :
    Linked (simpleClass (fullMaps a η) f) (C.move y f) (C.move z f) := by
  have fn := (A.data.win.center _ hf).1
  by_cases inside : restrict f (C.read y f) ∈ standard a η f
  · refine ⟨1,0,Or.inl one_ne_zero,?_⟩
    rw [one_smul,zero_smul,add_zero]
    exact (simple_iff _ fn _).mpr inside
  have small : finrank K (projectedMaps a η f) ≤ finrank K (standard a η f) + 1 := by
    rw [dim]
    exact A.upper _ hf
  have eq : standard a η f ⊔ Submodule.span K {restrict f (C.read y f)} =
      projectedMaps a η f := Submodule.eq_of_le_of_finrank_le
    (sup_le (mapped_full a η f) ((Submodule.span_singleton_le_iff_mem _ _).mpr (C.read_in f y)))
    (by rw [Submodule.finrank_sup_span_singleton inside];exact small)
  obtain ⟨p,hp,w,hw,e⟩ := Submodule.mem_sup.mp (eq.ge (C.read_in f z))
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hc : restrict f (C.read z f) - c • restrict f (C.read y f) ∈ standard a η f := by
    rw [← e,add_sub_cancel_right]
    exact hp
  refine ⟨-c,1,Or.inr one_ne_zero,?_⟩
  rw [one_smul,neg_smul,add_comm,← sub_eq_add_neg]
  have e : restrict f (C.read z f - c • C.read y f) ∈ standard a η f := by
    rw [map_sub,map_smul]
    exact hc
  have h := (simple_iff (fullMaps a η) fn _).mpr e
  rw [map_sub,map_smul] at h
  exact h


theorem remove
    (b y : V K) (c : K) (s : V K)
    (small : finrank K (C.move b - c • C.move y - (simpleClass (fullMaps a η)).flip s).range ≤ 1) :
    C.Corrected (b - c • y) s := by
  let M := C.read b - c • C.read y - tensor.flip s
  have eq : (fullMaps a η).mkQ.comp M =
      C.move b - c • C.move y - (simpleClass (fullMaps a η)).flip s := by
    apply LinearMap.ext
    intro f
    change (fullMaps a η).mkQ (C.read b f - c • C.read y f - tensor f s) =
      (fullMaps a η).mkQ (C.read b f) - c • (fullMaps a η).mkQ (C.read y f) -
        (fullMaps a η).mkQ (tensor f s)
    rw [map_sub,map_sub,map_smul]
  have sub (f : V K) (_ : f ∈ S) : restrict f (M f) ∈ projectedMaps a η f := by
    change restrict f (C.read b f - c • C.read y f - tensor f s) ∈ _
    rw [map_sub,map_sub,map_smul,restrict_tensor,sub_zero]
    exact Submodule.sub_mem _ (C.read_in f b) (Submodule.smul_mem _ _ (C.read_in f y))
  have good := A.no_extra_line P M (by rw [eq];exact small) sub
  intro f
  change columns a η (C.σ f) (b - c • y) - tensor f s ∈ _
  rw [map_sub,map_smul]
  exact good f



end FieldData

end
end Length39.Four
