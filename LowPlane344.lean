module

public import LowJoint344
public import Encode344

@[expose] public section

/-! Constant rank two forces the response span itself to have
dimension two. -/
namespace Rect33.Low
open Matrix Module MMRank Projection44 Rank344 Rank39 Rank38 Square39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}

local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _


theorem no_shared_line (n : Normal a η) (hz : 5 ≤ finrank K (Z a η))
    (Y : Submodule K (planeValues a η)) (dy : finrank K Y = 1)
    (L : Submodule K (V K)) (dl : finrank K L = 3)
    (same : ∀ u, u ≠ 0 → Y.comap (normalizedRead a η u) = L) : False := by
  obtain ⟨y,hy,yn⟩ := Y.ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (show 1 ≤ finrank K Y from dy.ge))
  have eq : Submodule.span K {y} = Y := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hy) (by rw [dy,finrank_span_singleton yn])
  let T : Z a η →ₗ[K] coordinateHyperplane η := (LinearMap.applyₗ y).comp (encode a η)
  let D := T.ker.map (Z a η).subtype
  have dd : 2 ≤ finrank K D := by
    unfold D
    rw [Submodule.finrank_map_subtype_eq]
    have sz := T.finrank_range_add_finrank_ker
    have hi := T.range.finrank_le
    have hf := hyper_dim η n.nonzero
    omega
  have into : M a η * D ≤ Eighteen.rowCode a η L := by
    apply Submodule.mul_le.mpr
    rintro m hm _ ⟨z,hz,rfl⟩
    rw [← rectWord_range a η n.nonzero] at hm
    obtain ⟨u,rfl⟩ := hm
    refine ⟨B a η z u,?_,a.betaOnLinearInto_secondConductor η z u⟩
    change B a η z u ∈ smallRows η L
    by_cases un : u = 0
    · rw [un,map_zero];exact Submodule.zero_mem _
    rw [smallRows,Submodule.mem_iInf]
    intro x
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    have mem : normalizedRead a η u x.val ∈ Y := (same u un).ge x.property
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (eq.ge mem)
    have e : y.val z = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hz)
    change (a.secondConductorIntoFamily η z u x.val).val = 0
    rw [← response_val]
    change (normalizedRead a η u x.val).val z = 0
    rw [← hc,Submodule.coe_smul,LinearMap.smul_apply,e,smul_zero]
  have cap := (Submodule.finrank_map_le (a.betaOnLinearInto (coordinateHyperplane η))
    (smallRows η L)).trans (smallRows_dim η n.nonzero L)
  have upper := (Submodule.finrank_mono into).trans cap
  have d := sizeM a η n.nonzero
  have nz (x) (hx : x ∈ M a η) (w) (hw : w ∈ D) (h : x*w = 0) : x = 0 ∨ w = 0 := by
    obtain ⟨z,_,rfl⟩ := hw
    exact n.nz _ hx _ (conductor_le_of_one_mem (rectB a η) _ n.one z.property) h
  have lower := coordinate_product_growth_of_noZeroDivisors (M a η) D
    (Submodule.one_le_finrank_iff.mp (by omega)) (Submodule.one_le_finrank_iff.mp (by omega)) nz
  omega

theorem two_columns [IsAlgClosed K] (n : Normal a η) (hz : 5 ≤ finrank K (Z a η))
    (he : 5 ≤ finrank K (E a η)) :
    finrank K (planeValues a η) = 2 := by
  have free (x : V K) (kill : ∀ u, normalizedRead a η u x = 0) : x = 0 := by
    by_contra xn
    apply no_common n hz he (Submodule.span K {x}) (finrank_span_singleton xn)
    intro u
    rw [Submodule.span_singleton_le_iff_mem,← response_kernel,← normalized_kernel]
    exact kill u
  have dim (u : Three K) (un : u ≠ 0) : finrank K (normalizedRead a η u).ker = 2 := by
    rw [normalized_kernel,response_kernel]
    exact every_two n hz he u un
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
  exact (no_shared_line n hz Y dy L dl same).elim

end
end Rect33.Low

#print axioms Rect33.Low.two_columns

