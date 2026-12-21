module

public import LeapsInBounds.Statements.MatMulRank

public section

/-! This file is independent of the proof library. -/
theorem MatrixRankCertificate.sameStatement40 :
    (∀ r : ℕ, (∃ (u v w : Fin r → Fin 4 → Fin 4 → ℂ),
        ∀ i j j' k k' i' : Fin 4,
          ∑ t, u t i j * v t j' k * w t k' i' =
            if j = j' ∧ k = k' ∧ i' = i then 1 else 0) → 40 ≤ r) ↔
      LeapsInBounds.MatMulRank.LowerBound 4 4 4 40 := Iff.rfl

#print axioms MatrixRankCertificate.sameStatement40
