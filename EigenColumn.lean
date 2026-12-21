module

public import SkewDimension

@[expose] public section

/-! A dependent row pair forces an extra three-dimensional subspace
inside the kernel of the skew constraint. -/
namespace Square39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K : Type*} [Field K]

open Rank38

variable {G : Submodule K (V K × V K)} (p : G)

def simpleRows : V K →ₗ[K] V K →ₗ[K] G where
  toFun y := (dotProductBilin K K y).smulRight p
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change ((x+y) ⬝ᵥ z) • p = (x ⬝ᵥ z) • p + (y ⬝ᵥ z) • p
    rw [add_dotProduct,add_smul]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro z
    change ((c • x) ⬝ᵥ z) • p = c • (x ⬝ᵥ z) • p
    rw [smul_dotProduct,smul_eq_mul,mul_smul]

theorem simple_injective (pn : p ≠ 0) : Function.Injective (simpleRows p) := by
  intro x y h
  funext i
  have eq : (x ⬝ᵥ Pi.single i 1) • p = (y ⬝ᵥ Pi.single i 1) • p :=
    DFunLike.congr_fun h (Pi.single i 1)
  simp only [dotProduct_single,mul_one] at eq
  exact smul_left_injective K pn eq

theorem skew_mem (x y : V K) (c d : K) (nz : c ≠ 0 ∨ d ≠ 0)
    (h : c • p.val.1 + d • p.val.2 = 0) :
    (coordinateHyperplane (c • x+d • y)).map (simpleRows p) ≤ (skew G x y).ker := by
  rintro _ ⟨r,hr,rfl⟩
  change (c • x+d • y) ⬝ᵥ r = 0 at hr
  rw [dotProduct_comm,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hr
  change (r ⬝ᵥ x) • p.val.2 - (r ⬝ᵥ y) • p.val.1 = 0
  have test : d • ((r ⬝ᵥ x) • p.val.2 - (r ⬝ᵥ y) • p.val.1) = 0 := by
    rw [smul_sub,smul_comm d (r ⬝ᵥ x),eq_neg_of_add_eq_zero_right h,
      smul_neg,smul_smul,smul_smul,mul_comm (r ⬝ᵥ x),eq_neg_of_add_eq_zero_left hr,
      neg_smul,neg_neg,sub_self]
  by_cases dn : d ≠ 0
  · exact (smul_eq_zero.mp test).resolve_left dn
  have dz := not_not.mp dn
  have cn := nz.resolve_right dn
  rw [dz,zero_smul,add_zero] at h
  rw [dz,zero_mul,add_zero] at hr
  rw [(smul_eq_zero.mp h).resolve_left cn,(mul_eq_zero.mp hr).resolve_left cn,
    zero_smul,smul_zero,sub_self]

theorem small_intersection {H : Submodule K (V K →ₗ[K] G)}
    (X : Submodule K (V K)) (dim : finrank K X = 3)
    (R : Submodule K (V K →ₗ[K] G)) (le : R ≤ H)
    (inH : X.map (simpleRows p) ≤ H) (pn : p ≠ 0)
    (S : Submodule K (V K)) (hs : finrank K S ≤ 1)
    (core : ∀ r, simpleRows p r ∈ R → r ∈ S) (hh : finrank K H ≤ 12) :
    finrank K R ≤ 10 := by
  let T := simpleRows p
  have size : finrank K (X.map T) = 3 := by
    rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj
      (show Function.Injective (T.domRestrict X) from fun _ _ e =>
        Subtype.ext (simple_injective p pn e))]
    exact dim
  have sub : X.map T ⊓ R ≤ S.map T := by
    rintro _ ⟨⟨r,_,rfl⟩,hr⟩
    exact ⟨r,core r hr,rfl⟩
  have hi := ((Submodule.finrank_mono sub).trans (Submodule.finrank_map_le T S)).trans hs
  have lo := (Submodule.finrank_mono (sup_le inH le)).trans hh
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (K:=K) (V:=V K →ₗ[K] G) (X.map T) R
  rw [size] at eq
  change finrank K ↥(X.map T ⊔ R : Submodule K (V K →ₗ[K] G)) ≤ 12 at lo
  omega

end
end Square39
