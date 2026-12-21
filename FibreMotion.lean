module

public import FullReduction

@[expose] public section

/-! Specialization inside a fixed subspace of the defect domain
along a moving hyperplane. -/
namespace Moving39
open Module MMRank Matrix Projection44
noncomputable section
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y]
variable (Q : X →ₗ[K] V K →ₗ[K] Y) (v : V K)


def wedge : V K →ₗ[K] X →ₗ[K] V K →ₗ[K] Y where
  toFun f :=
    { toFun := fun x => (f ⬝ᵥ v) • Q x - (dotProductBilin K K f).smulRight (Q x v)
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro u
        change (f ⬝ᵥ v) • Q (x+y) u - (f ⬝ᵥ u) • Q (x+y) v =
          ((f ⬝ᵥ v) • Q x u - (f ⬝ᵥ u) • Q x v) + ((f ⬝ᵥ v) • Q y u - (f ⬝ᵥ u) • Q y v)
        rw [map_add,LinearMap.add_apply,LinearMap.add_apply,smul_add,smul_add]
        abel
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro u
        change (f ⬝ᵥ v) • Q (c • x) u - (f ⬝ᵥ u) • Q (c • x) v =
          c • ((f ⬝ᵥ v) • Q x u - (f ⬝ᵥ u) • Q x v)
        rw [map_smul,LinearMap.smul_apply,LinearMap.smul_apply,smul_sub,
          smul_comm _ c,smul_comm (f ⬝ᵥ u) c] }
  map_add' := by
    intro f g
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro u
    change ((f+g) ⬝ᵥ v) • Q x u - ((f+g) ⬝ᵥ u) • Q x v =
      ((f ⬝ᵥ v) • Q x u - (f ⬝ᵥ u) • Q x v) + ((g ⬝ᵥ v) • Q x u - (g ⬝ᵥ u) • Q x v)
    rw [add_dotProduct,add_dotProduct,add_smul,add_smul]
    abel
  map_smul' := by
    intro c f
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro u
    change ((c • f) ⬝ᵥ v) • Q x u - ((c • f) ⬝ᵥ u) • Q x v =
      c • ((f ⬝ᵥ v) • Q x u - (f ⬝ᵥ u) • Q x v)
    rw [smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,mul_smul,mul_smul,smul_sub]

omit [FiniteDimensional K X] in
theorem wedge_ker (f : V K) (fn : f ⬝ᵥ v ≠ 0) : (wedge Q v f).ker = fibre Q f := by
  ext x
  rw [LinearMap.mem_ker]
  constructor
  · intro h u hu
    have e : (f ⬝ᵥ v) • Q x u - (f ⬝ᵥ u) • Q x v = 0 := DFunLike.congr_fun h u
    rw [hu,zero_smul,sub_zero] at e
    exact (smul_eq_zero.mp e).resolve_left fn
  · intro h
    apply LinearMap.ext
    intro u
    change (f ⬝ᵥ v) • Q x u - (f ⬝ᵥ u) • Q x v = 0
    rw [fibre_value Q f x h v fn u,smul_smul,mul_div_cancel₀ _ fn,sub_self]

end
end Moving39
