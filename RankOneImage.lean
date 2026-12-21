module

public import FourPlanes

@[expose] public section

/-! A linear family of maps of rank at most one with no common
kernel has a common image line. -/
namespace Square39
open Module
noncomputable section
variable {K U A B : Type*} [Field K]
  [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  [AddCommGroup U] [Module K U]
  [AddCommGroup B] [Module K B]

theorem rank_one_image (T : U →ₗ[K] A →ₗ[K] B) (da : 2 ≤ finrank K A)
    (small : ∀ u : U, finrank K (T u).range ≤ 1)
    (free : ∀ x : A, (∀ u, T u x = 0) → x = 0) :
    ∃ L : Submodule K B, finrank K L = 1 ∧ ∀ u, (T u).range ≤ L := by
  let _ : Nontrivial A := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank K A)
  obtain ⟨x,hx⟩ := exists_ne (0 : A)
  obtain ⟨u,hu⟩ := not_forall.mp (mt (free x) hx)
  have ker : (T u).ker ≠ ⊥ := by
    intro e
    have h := (T u).finrank_range_add_finrank_ker
    rw [e,finrank_bot] at h
    have := small u
    omega
  obtain ⟨z,hz,zn⟩ := (T u).ker.ne_bot_iff.mp ker
  have zm : T u z = 0 := hz
  obtain ⟨w,hw⟩ := not_forall.mp (mt (free z) zn)
  let L := Submodule.span K {T u x}
  have dl : finrank K L = 1 := finrank_span_singleton hu
  have same (v : U) (hv : T v z ≠ 0) : (T v).range = L := by
    have e : T (u+v) z = T v z := by rw [map_add,LinearMap.add_apply,zm,zero_add]
    have le : (T (u+v)).range ≤ (T v).range := by
      have top : Submodule.span K {T v z} = (T (u+v)).range :=
        Submodule.eq_of_le_of_finrank_le
          ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨z,e⟩)
          (by rw [finrank_span_singleton hv]; exact small _)
      rw [← top]
      exact (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨_,rfl⟩
    symm
    apply Submodule.eq_of_le_of_finrank_le _ (by rw [dl];exact small v)
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    have id : T u x = T (u+v) x - T v x := by
      rw [map_add,LinearMap.add_apply,add_sub_cancel_right]
    rw [id]
    exact Submodule.sub_mem _ (le ⟨_,rfl⟩) ⟨_,rfl⟩
  refine ⟨L,dl,?_⟩
  intro v
  by_cases hv : T v z = 0
  · have e : T (v+w) z ≠ 0 := by rw [map_add,LinearMap.add_apply,hv,zero_add];exact hw
    rintro _ ⟨s,rfl⟩
    have id : T v s = T (v+w) s - T w s := by
      rw [map_add,LinearMap.add_apply,add_sub_cancel_right]
    rw [id]
    exact L.sub_mem ((same _ e).le ⟨_,rfl⟩) ((same _ hw).le ⟨_,rfl⟩)
  exact (same _ hv).le

end
end Square39
