module

public import FirstProduct40

@[expose] public section

/-! Binary forms in affine coordinates. All degree bounds include zero. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Polynomial
noncomputable section
variable {K : Type*} [Field K]

structure PolynomialModel (E : Submodule K (M4 K)) (r : ℕ) where
  P : V K ≃ₗ[K] ↥(Polynomial.degreeLT K 4)
  C : ↥(Polynomial.degreeLT K (r+3)) ≃ₗ[K] E
  L : Polynomial K →ₗ[K] V K
  read : ∀ u h, u ᵥ* (C h).val = L ((P u).val * h.val)

end
end Length39.Small
