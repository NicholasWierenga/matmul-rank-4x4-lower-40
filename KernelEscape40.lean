module

public import SimpleFamilies40

@[expose] public section

/-! On a fixed kernel line there are at most two simple symmetrizer directions through each point. -/
namespace Length39.Four.Chart
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39 High39.Last
noncomputable section
variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] P3 K →ₗ[K] V K}


namespace Rich

variable (A : Rich T)
include A

omit [FiniteDimensional K H] in
theorem escape (hu : (highPoint T).Nonempty) {F : Rect K} (hf : F ∈ symmSpace T)
    (fn : F ≠ 0) (rank : finrank K F.range ≤ 1) (r : P3 K) (rn : r ≠ 0) (fr : F r = 0) :
    ∃ L : Submodule K (P3 K), L ≠ ⊤ ∧ ∀ x, F x ≠ 0 → x ∉ L →
      ∀ C ∈ Z T r, C ≠ 0 → finrank K C.range ≤ 1 → C x ≠ 0 := by
  have bad : F.ker ≠ ⊤ := fun h => fn (LinearMap.ker_eq_top.mp h)
  by_cases ex : ∃ B ∈ Z T r, B ∉ Submodule.span K {F} ∧ finrank K B.range ≤ 1
  · obtain ⟨B,hB,out,tiny⟩ := ex
    refine ⟨B.ker,fun h => out (by rw [LinearMap.ker_eq_top.mp h];exact Submodule.zero_mem _),?_⟩
    intro x fx bx C hC cn _ zero
    have outside : C ∉ Submodule.span K {F} := by
      intro h
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
      rw [LinearMap.smul_apply] at zero
      exact cn (by rw [(smul_eq_zero.mp zero).resolve_right fx,zero_smul])
    have sub : Submodule.span K {F} ⊔ Submodule.span K {C} ≤ Z T r :=
      sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨hf,fr⟩)
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hC)
    have eq := Submodule.eq_of_le_of_finrank_le sub (by
      rw [Submodule.finrank_sup_span_singleton outside,finrank_span_singleton fn]
      exact A.low r rn)
    obtain ⟨R,hR,S,hS,e⟩ := Submodule.mem_sup.mp (eq.ge hB)
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hR
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hS
    have bn : B x ≠ 0 := fun e => bx (LinearMap.mem_ker.mpr e)
    have hit : B x = (a • F) x := by rw [← e,LinearMap.add_apply,LinearMap.smul_apply b,
      zero,smul_zero,add_zero]
    have low : finrank K (a • F).range ≤ 1 := by
      apply le_trans _ rank
      apply Submodule.finrank_mono
      rintro _ ⟨u,rfl⟩
      exact ⟨a • u,map_smul F _ _⟩
    exact out (Submodule.mem_span_singleton.mpr
      ⟨a,(A.one_image hu hB.1 ((symmSpace T).smul_mem _ hf) tiny low x bn hit).symm⟩)
  refine ⟨F.ker,bad,?_⟩
  intro x fx _ C hC cn low zero
  apply ex
  refine ⟨C,hC,?_,low⟩
  intro h
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
  rw [LinearMap.smul_apply] at zero
  exact cn (by rw [(smul_eq_zero.mp zero).resolve_right fx,zero_smul])

end Rich

end
end Length39.Four.Chart
