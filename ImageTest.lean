module

public import ThreeLeft

@[expose] public section

/-! If no injective row occurs along an affine line through
a point with a one-dimensional kernel, the first-order variation
on that kernel belongs to the image at the point. -/
namespace High39.Planes
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K Y : Type*} [Field K] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

variable (Q : V K →ₗ[K] V K →ₗ[K] Y)
variable {v u b : V K}

omit [FiniteDimensional K Y] in
theorem image_test [Infinite K] (cap : finrank K (Q v).ker ≤ 1)
    (bn : b ≠ 0) (kill : Q v b = 0)
    (none : ∀ t : K, ¬Function.Injective (Q (u-t • v))) :
    Q u b ∈ (Q v).range := by
  by_contra out
  let q := Q u b
  let L := Submodule.span K {q}
  let A := L.mkQ.comp (Q v)
  let B := L.mkQ.comp (Q u)
  have sub : A.ker ≤ (Q v).ker := by
    intro x hx
    have h : Q v x ∈ L := (Submodule.Quotient.mk_eq_zero L).mp hx
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    by_cases cn : c = 0
    · rw [LinearMap.mem_ker,← hc,cn,zero_smul]
    exact (out ((Submodule.smul_mem_iff _ cn).mp (by rw [hc];exact ⟨_,rfl⟩))).elim
  have d := A.finrank_range_add_finrank_ker
  have h := (Submodule.finrank_mono sub).trans cap
  obtain ⟨c,hc⟩ := (finite_drop A B).exists_notMem
  have ge : finrank K A.range ≤ finrank K (B - c • A).range := le_of_not_gt hc
  have k := (B - c • A).finrank_range_add_finrank_ker
  have step : B-c • A = L.mkQ.comp (Q (u-c • v)) := by
    rw [map_sub,map_smul,LinearMap.comp_sub,LinearMap.comp_smul]
  have ev : Q (u-c • v) b = q := by
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,kill,smul_zero,sub_zero]
  have inker : b ∈ (B-c • A).ker := by
    rw [step,LinearMap.mem_ker,LinearMap.comp_apply,ev]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Set.mem_singleton _))
  have eq := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr inker)
    (by rw [finrank_span_singleton bn];omega)
  apply none c
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have mem : x ∈ (B-c • A).ker := by rw [step,LinearMap.mem_ker,LinearMap.comp_apply,hx,map_zero]
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp (eq.ge mem)
  rw [map_smul,ev] at hx
  have qn : q ≠ 0 := fun e => out (by change q ∈ (Q v).range;rw [e];exact Submodule.zero_mem _)
  rw [(smul_eq_zero.mp hx).resolve_right qn,zero_smul]

end
end High39.Planes
