module

public import Coordinates334

@[expose] public section

/-! If a two-dimensional space has eigenvectors of two distinct
eigenvalues, then every eigenvector lies on one of the two lines. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem two_lines (dim : finrank K V = 2) (T : V →ₗ[K] V)
    (x y z : V) (a b c : K) (hx : T x = a • x) (hy : T y = b • y) (hz : T z = c • z)
    (nx : x ≠ 0) (ny : y ≠ 0) (ab : a ≠ b) :
    z ∈ Submodule.span K {x} ∨ z ∈ Submodule.span K {y} := by
  have out : y ∉ Submodule.span K {x} := by
    intro h
    obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp h
    apply ab
    apply smul_left_injective K ny
    change a • d • x = b • d • x
    rw [← hy,map_smul,hx,smul_comm]
  have top : Submodule.span K {x} ⊔ Submodule.span K {y} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Submodule.finrank_sup_span_singleton out,finrank_span_singleton nx,dim]
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (show z ∈ _ from top.symm ▸
    (Submodule.mem_top : z ∈ (⊤ : Submodule K V)))
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hv
  by_cases zr : r = 0
  · right
    rw [zr,zero_smul,zero_add]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  by_cases zs : s = 0
  · left
    rw [zs,zero_smul,add_zero]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  rw [map_add,map_smul,map_smul,hx,hy,smul_add,smul_smul,smul_smul,smul_smul,smul_smul] at hz
  have eq : (r*a-c*r) • x = (c*s-s*b) • y := by
    rw [sub_smul,sub_smul]
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using hz)
  have zero : c*s-s*b = 0 := by
    by_contra hn
    apply out
    apply (Submodule.smul_mem_iff _ hn).mp
    rw [← eq]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  have zy := mul_right_cancel₀ zs ((sub_eq_zero.mp zero).trans (mul_comm _ _))
  rw [zero,zero_smul] at eq
  have zx := mul_right_cancel₀ zr ((mul_comm _ _).trans
    (sub_eq_zero.mp ((smul_eq_zero.mp eq).resolve_right nx)))
  exact (ab (zx.trans zy)).elim

end
end Rank334

#print axioms Rank334.two_lines
