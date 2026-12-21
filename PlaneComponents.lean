module

public import FullReduction

@[expose] public section

/-! Separate a distinguished functional on a plane from its
one-dimensional kernel. -/
namespace Moving39
open Module
noncomputable section
variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X]

theorem plane_components [FiniteDimensional K X] (Y : Submodule K X) (dy : finrank K Y = 2)
    (φ : Dual K X) (e : X) (he : e ∈ Y) (unit : φ e = 1) :
    ∃ w ∈ Y, w ≠ 0 ∧ φ w = 0 ∧ ∀ x ∈ Y, ∃ c : K, x = φ x • e + c • w := by
  let L := φ.domRestrict Y
  have hn : L ≠ 0 := fun h => zero_ne_one
    ((show φ e = 0 from DFunLike.congr_fun h (⟨e,he⟩ : Y)).symm.trans unit)
  have pos := Submodule.one_le_finrank_iff.mpr (mt LinearMap.range_eq_bot.mp hn)
  have d := L.finrank_range_add_finrank_ker
  have high := L.range.finrank_le
  rw [finrank_self] at high
  have size : finrank K L.ker = 1 := by omega
  have nz : L.ker ≠ ⊥ := Submodule.one_le_finrank_iff.mp size.ge
  obtain ⟨w,hw,wn⟩ := L.ker.ne_bot_iff.mp nz
  have full : Submodule.span K {w} = L.ker := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hw)
    (by rw [size,finrank_span_singleton wn])
  refine ⟨w.val,w.property,fun h => wn (Subtype.ext h),hw,?_⟩
  intro x hx
  let r : Y := ⟨x-φ x • e,Y.sub_mem hx (Y.smul_mem _ he)⟩
  have mem : r ∈ L.ker := by
    change φ (x-φ x • e) = 0
    rw [map_sub,map_smul,unit,smul_eq_mul,mul_one,sub_self]
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (full.ge mem)
  have eq : c • w.val = x - φ x • e := congrArg Subtype.val hc
  exact ⟨c,by rw [eq];abel⟩

end
end Moving39
