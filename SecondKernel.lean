module

public import FiveRequired

@[expose] public section

/-! In a commuting pencil with a common kernel, a member kills
a second independent vector. -/
namespace Five39
open Module Rank38
noncomputable section
variable {K S : Type*} [Field K] [IsAlgClosed K]
  [AddCommGroup S] [Module K S] [FiniteDimensional K S]

theorem second_kernel (A B : End K S) (comm : ∀ x, A (B x) = B (A x))
    (dim : 2 ≤ finrank K S) (x : S) (xn : x ≠ 0) (ax : A x = 0) (bx : B x = 0) :
    ∃ y ∉ Submodule.span K {x}, ∃ s t : K, (s ≠ 0 ∨ t ≠ 0) ∧ s • A y + t • B y = 0 := by
  let L := Submodule.span K {x}
  have kills (T : End K S) (hx : T x = 0) (v : S) (h : v ∈ L) : T v = 0 := by
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp h
    rw [map_smul,hx,smul_zero]
  have stable (T : End K S) (h : T x = 0) : L ≤ L.comap T :=
    fun v hv => show T v ∈ L from (kills T h v hv).symm ▸ L.zero_mem
  let A' : End K (S ⧸ L) := L.mapQ L A (stable A ax)
  let B' : End K (S ⧸ L) := L.mapQ L B (stable B bx)
  let _ : Nontrivial (S ⧸ L) := Module.nontrivial_of_finrank_pos (by
    rw [Submodule.finrank_quotient,show finrank K L = 1 from finrank_span_singleton xn]
    omega : 0 < finrank K (S ⧸ L))
  have hc (y : S ⧸ L) : A' (B' y) = B' (A' y) := by
    obtain ⟨v,rfl⟩ := L.mkQ_surjective y
    exact congrArg L.mkQ (comm v)
  obtain ⟨z,c,d,zn,h1,h2⟩ := eigen_commuting A' B' hc
  obtain ⟨y,rfl⟩ := L.mkQ_surjective z
  refine ⟨y,fun h => zn ((Submodule.Quotient.mk_eq_zero L).mpr h),?_⟩
  have ha : A y - c • y ∈ L := by
    rw [← L.ker_mkQ,LinearMap.mem_ker,map_sub,map_smul]
    exact sub_eq_zero.mpr h1
  have hb : B y - d • y ∈ L := by
    rw [← L.ker_mkQ,LinearMap.mem_ker,map_sub,map_smul]
    exact sub_eq_zero.mpr h2
  by_cases ne : d ≠ 0 ∨ c ≠ 0
  · refine ⟨d,-c,ne.imp_right (fun h => neg_ne_zero.mpr h),?_⟩
    have h := kills A ax _ hb
    have k := kills B bx _ ha
    rw [map_sub,map_smul,comm] at h
    rw [map_sub,map_smul] at k
    rw [neg_smul,← sub_eq_add_neg,← sub_eq_zero.mp h,← sub_eq_zero.mp k,sub_self]
  push Not at ne
  rw [ne.2,zero_smul,sub_zero] at ha
  rw [ne.1,zero_smul,sub_zero] at hb
  obtain ⟨p,hp⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp hb
  by_cases h : p = 0
  · exact ⟨1,0,Or.inl one_ne_zero,by rw [← hp,h,zero_smul,one_smul,zero_smul,add_zero]⟩
  exact ⟨q,-p,Or.inr (neg_ne_zero.mpr h),by
    rw [← hp,← hq,neg_smul,smul_comm q p,add_neg_cancel]⟩

end
end Five39
