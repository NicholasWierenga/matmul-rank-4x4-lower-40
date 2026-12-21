module

public import CombinedReads

@[expose] public section

/-! At a singular parameter, the response cokernel has dimension
two. At a second parameter that kills one of the same labels, its
image in this cokernel has dimension at most one. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

local instance valueGroup (a : Square K I) (η : V K) :
    AddCommGroup (planeValues a η) := Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _

abbrev nextImage (a : Square K I) (η v w : V K) :
    V K →ₗ[K] (planeValues a η ⧸ (normalizedRead a η v).range) :=
  (normalizedRead a η v).range.mkQ.comp (normalizedRead a η w)

theorem kills_image (T : planeValues a η →ₗ[K] V K)
    (kill : ∀ x, T (normalizedRead a η r x) = 0) (y : planeValues a η)
    (hy : (normalizedRead a η r).range.mkQ y = 0) : T y = 0 := by
  obtain ⟨x,rfl⟩ := (Submodule.Quotient.mk_eq_zero _).mp hy
  exact kill x

theorem next_rank (prep : Prepared a η) (many : 7 ≤ finrank K (fullZ a η))
    (d : finrank K (planeValues a η) = 5) (rn : r ≠ 0)
    (i : I) (hi : Reads a η i) (zi : words a η r i = 0) (si : words a η s i = 0) :
    finrank K (nextImage a η r s).range ≤ 1 := by
  let _ : AddCommGroup (planeValues a η) := Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  let U := (normalizedRead a η r).range
  have small : finrank K (planeValues a η ⧸ U) ≤ 2 := by
    have eq := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=V K) (V₂:=planeValues a η)
      (normalizedRead a η r)
    rw [normal_kernel,show finrank K (V K) = 4 by simp [V]] at eq
    have cap := cap_ker prep many r rn
    unfold U
    rw [Submodule.finrank_quotient]
    omega
  by_contra! big
  have onto : Function.Surjective (nextImage a η r s) := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    exact le_antisymm (Submodule.finrank_le _) (small.trans big)
  obtain ⟨T,hT⟩ := hi
  have kill (x : V K) : T (normalizedRead a η r x) = 0 := by rw [hT,zi,zero_smul]
  have zero (y : planeValues a η) : T y = 0 := by
    obtain ⟨x,hx⟩ := onto (U.mkQ y)
    have eq : U.mkQ (y - normalizedRead a η s x) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hx.symm
    have h := kills_image T kill _ eq
    rwa [map_sub,hT,si,zero_smul,sub_zero] at h
  obtain ⟨p,hp⟩ := unit_row prep
  apply (prep.hn i).2.2
  apply rowLinearEquiv.injective
  rw [rowLinearEquiv_apply,map_zero]
  apply LinearMap.ext
  intro x
  have h := zero (normalizedRead a η p x)
  rw [hT,hp,Pi.one_apply,one_smul] at h
  exact h

theorem in_line (i : I) (hi : Reads a η i) (zi : words a η r i = 0)
    (si : words a η s i ≠ 0) :
    (a.W i).transpose ∈ matricesInto (S:=Fin 4) (coordinateOrthogonal (nextImage a η r s).ker) := by
  obtain ⟨T,hT⟩ := hi
  have kill (x : V K) : T (normalizedRead a η r x) = 0 := by rw [hT,zi,zero_smul]
  apply (mem_matricesInto _ _).mpr
  rintro _ ⟨y,rfl⟩ x hx
  have e := kills_image T kill (normalizedRead a η s x) hx
  rw [hT] at e
  have h := (smul_eq_zero.mp e).resolve_left si
  change x ⬝ᵥ (y ᵥ* (a.W i).transpose) = 0
  rw [vecMul_transpose,dotProduct_mulVec,h,zero_dotProduct]

end
end High39
