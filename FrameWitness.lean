module

public import FourPlanes

@[expose] public section

/-! Reindex a four-dimensional frame to put a nonzero minor in
positions one and two. -/
namespace Square39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K : Type*} [Field K]

open Rank38

def permute (σ : Equiv.Perm (Fin 4)) : V K ≃ₗ[K] V K where
  toFun x := x ∘ σ
  invFun x := x ∘ σ.symm
  left_inv := by intro x;funext i;simp
  right_inv := by intro x;funext i;simp
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

theorem swap_two (a b : Fin 4) (an : a ≠ 0) (bn : b ≠ 0) (ne : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧ σ 1 = a ∧ σ 2 = b := by
  let τ := Equiv.swap (1 : Fin 4) a
  have h0 : τ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) an.symm
  have h1 : τ 1 = a := Equiv.swap_apply_left _ _
  let c := τ.symm b
  have cn : c ≠ 0 := fun h => bn (by rw [← τ.apply_symm_apply b,show τ.symm b = 0 from h,h0])
  have co : c ≠ 1 := by
    intro h
    exact ne (by rw [← τ.apply_symm_apply b,show τ.symm b = 1 from h,h1])
  refine ⟨(Equiv.swap (2 : Fin 4) c).trans τ,?_,?_,?_⟩
  · rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by decide) cn.symm,h0]
  · rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by decide) co.symm,h1]
  · rw [Equiv.trans_apply,Equiv.swap_apply_left]
    exact τ.apply_symm_apply b

theorem permuted_basis (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    (permute (K:=K) σ).symm (Pi.single i 1) = Pi.single (σ i) 1 := by
  funext j
  change (Pi.single i (1 : K) : V K) (σ.symm j) = _
  simp only [Pi.single_apply,Equiv.symm_apply_eq]

theorem has_witness (x y : V K)
    (xn : x 0 ≠ 0) (yn : y 0 ≠ 0)
    (un : x ∉ Submodule.span K {Pi.single 0 1})
    (vn : y ∉ Submodule.span K {Pi.single 0 1,x}) :
    ∃ σ : Equiv.Perm (Fin 4), witness (permute σ x) (permute σ y) := by
  let e : V K := Pi.single 0 1
  have lit : ∃ a, a ≠ 0 ∧ x a ≠ 0 := by
    by_contra! h
    apply un
    refine Submodule.mem_span_singleton.mpr ⟨x 0,?_⟩
    funext i
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi,h i hi]
  obtain ⟨a,an,ha⟩ := lit
  have ex : ∃ b, b ≠ 0 ∧ x a*y b-x b*y a ≠ 0 := by
    by_contra! h
    apply vn
    let c := y a / x a
    have eq : y = (y 0 - c*x 0) • e + c • x := by
      funext i
      by_cases hi : i = 0
      · simp [hi,e]
      · simp [hi,e,c]
        have he := sub_eq_zero.mp (h i hi)
        field_simp
        exact (mul_comm _ _).trans (he.trans (mul_comm _ _))
    rw [eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [e])))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  obtain ⟨b,bn,hb⟩ := ex
  have ne : a ≠ b := fun h => hb (by rw [h,sub_self])
  obtain ⟨σ,h0,h1,h2⟩ := swap_two a b an bn ne
  refine ⟨σ,?_⟩
  change x (σ 0) ≠ 0 ∧ y (σ 0) ≠ 0 ∧ x (σ 1)*y (σ 2)-x (σ 2)*y (σ 1) ≠ 0
  rwa [h0,h1,h2,and_iff_right xn,and_iff_right yn]

end
end Square39
