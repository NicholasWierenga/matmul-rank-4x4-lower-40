module

public import RankBridge40

@[expose] public section

/-! It suffices to work over uncountable algebraically closed fields.
This purely algebraic extension avoids any analytic assumptions about the base. -/
namespace MatrixRankCertificate
open MMRank Projection44
noncomputable section

theorem by_extension
    (no : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K],
      ∀ a : Square K (Fin 39), a.toCoefficients.NonzeroTerms → False) :
    Claim 4 4 4 40 := by
  let R := MvPolynomial (Set ℕ) ℂ
  let L := FractionRing R
  have : Uncountable (Set ℕ) := by
    constructor
    intro e
    obtain ⟨f,hf⟩ := exists_surjective_nat (Set ℕ)
    exact Function.cantor_surjective f hf
  have : Uncountable R := (MvPolynomial.X_injective (R:=ℂ) (σ:=Set ℕ)).uncountable
  have : Uncountable L := (IsFractionRing.injective R L).uncountable
  have : Uncountable (AlgebraicClosure L) := (algebraMap L (AlgebraicClosure L)).injective.uncountable
  apply of_algorithm_bound
  intro r alg
  let b := alg.map ((algebraMap R L).comp (MvPolynomial.C (σ:=Set ℕ) (R:=ℂ)))
  apply Nat.succ_le_of_lt
  simpa only [Fintype.card_fin] using
    b.length_gt_of_no_normalized_algClosure (by decide) (by decide) 39
      (fun a h => no (AlgebraicClosure L) a h.nonzero_terms)

end
end MatrixRankCertificate

#print axioms MatrixRankCertificate.by_extension
