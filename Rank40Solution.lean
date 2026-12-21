module

public import RankForty

public section

/-! Exact complex tensor rank of four-by-four matrix multiplication.
The theorem statement uses only Mathlib definitions. -/
theorem MatrixRankCertificate.exactLower40 :
    ∀ r : ℕ, (∃ (u v w : Fin r → Fin 4 → Fin 4 → ℂ),
        ∀ i j j' k k' i' : Fin 4,
          ∑ t, u t i j * v t j' k * w t k' i' =
            if j = j' ∧ k = k' ∧ i' = i then 1 else 0) → 40 ≤ r :=
  MatrixRankCertificate.lower40

#print axioms MatrixRankCertificate.exactLower40
