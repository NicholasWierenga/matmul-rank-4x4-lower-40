module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Complex.Basic

public section

/-!
# A lower bound for exact complex 4 × 4 matrix multiplication

A term consists of a linear form in the first matrix with coefficients
`u t i j`, a linear form in the second with coefficients `v t j' k`, and
output weights `w t k' i'` for entry `(i', k')`. The right side gives the
coefficient of the input monomial in that entry of the matrix product.
Equality for every choice of the six indices gives all 4,096 identities.
The factors may have zero entries or even be zero.

This module specifies the question independently of the proof library.
The solution gives the same theorem in a separate Lean environment.
-/

/-- Every exact complex bilinear formula for the product of two 4 × 4
matrices uses at least forty products of linear forms. -/
theorem MatrixRankCertificate.exactLower40 :
    ∀ r : ℕ, (∃ (u v w : Fin r → Fin 4 → Fin 4 → ℂ),
        ∀ i j j' k k' i' : Fin 4,
          ∑ t, u t i j * v t j' k * w t k' i' =
            if j = j' ∧ k = k' ∧ i' = i then 1 else 0) → 40 ≤ r := by
  sorry
