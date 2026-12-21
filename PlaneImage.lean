module

public import RankOneImage

@[expose] public section

/-! Constant rank two, split according to whether two kernels are
complementary. In the complementary case every map has the same image. -/
namespace Square39
open Module Rank38
noncomputable section
variable {K U S T : Type*} [Field K]
  [AddCommGroup U] [Module K U]
  [AddCommGroup S] [Module K S] [FiniteDimensional K S]
  [AddCommGroup T] [Module K T]

variable (P : U →ₗ[K] S →ₗ[K] T) (ds : finrank K S = 4)
variable (dk : ∀ u : U, u ≠ 0 → finrank K (P u).ker = 2)
include ds dk

theorem plane_range_size (u : U) (hu : u ≠ 0) : finrank K (P u).range = 2 := by
  have e := (P u).finrank_range_add_finrank_ker
  rw [dk _ hu,ds] at e
  omega

theorem plane_image [Infinite K] (w : U) (wn : w ≠ 0) (v : U)
    (hv : 2 ≤ finrank K ((P v).domRestrict (P w).ker).range) :
    ∀ u, (P u).range ≤ (P w).range := by
  let L := (P w).ker
  have ub (u : U) : finrank K (P u).range ≤ 2 := by
    by_cases h : u = 0
    · rw [h,map_zero,LinearMap.range_zero,finrank_bot];decide
    exact (plane_range_size P ds dk u h).le
  have step (t : U) (large : 2 ≤ finrank K ((P t).domRestrict L).range) :
      (P t).range ≤ (P w).range := by
    let Y := ((P t).domRestrict L).range
    have le : Y ≤ (P (w+t)).range := by
      rintro _ ⟨x,rfl⟩
      exact ⟨x.val,by rw [map_add,LinearMap.add_apply,show P w x.val = 0 from x.property,zero_add];rfl⟩
    have eq := Submodule.eq_of_le_of_finrank_le le ((ub _).trans large)
    have h : (P w).range ≤ (P t).range := by
      rintro _ ⟨x,rfl⟩
      have sub : Y ≤ (P t).range := by rintro _ ⟨s,rfl⟩;exact ⟨s.val,rfl⟩
      have e : P w x = P (w+t) x - P t x := by
        rw [map_add,LinearMap.add_apply,add_sub_cancel_right]
      rw [e]
      exact Submodule.sub_mem _ (sub (eq.ge ⟨_,rfl⟩)) ⟨_,rfl⟩
    exact (Submodule.eq_of_le_of_finrank_le h
      ((ub _).trans_eq (plane_range_size _ ds dk w wn).symm)).ge
  intro u
  obtain ⟨c,hc⟩ := (finite_drop ((P v).domRestrict L) ((P u).domRestrict L)).exists_notMem
  have le : 2 ≤ finrank K ((P (u-c • v)).domRestrict L).range := by
    rw [map_sub,map_smul]
    exact hv.trans (le_of_not_gt hc)
  rintro _ ⟨x,rfl⟩
  have e : P u x = P (u-c • v) x + c • P v x := by
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,sub_add_cancel]
  rw [e]
  exact Submodule.add_mem _ (step _ le ⟨_,rfl⟩) (Submodule.smul_mem _ _ (step v hv ⟨_,rfl⟩))

end
end Square39
