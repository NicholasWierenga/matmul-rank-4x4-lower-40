module

public import Rank39
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
A coefficient-level interface to the matrix multiplication rank problem.
A term with weights u, v and w represents the two transposed inputs and
the output in MMRank's BA convention.  In particular a zero term is allowed.
-/
namespace MatrixRankCertificate
open Matrix
noncomputable section

/-- The statement of the bound, unfolded to ordinary functions and sums. -/
def Claim (n m p a : ℕ) : Prop :=
  ∀ r : ℕ, (∃ (u : Fin r → Fin n → Fin m → ℂ) (v : Fin r → Fin m → Fin p → ℂ)
    (w : Fin r → Fin p → Fin n → ℂ),
    ∀ (i : Fin n) (j j' : Fin m) (k k' : Fin p) (i' : Fin n),
      ∑ t, u t i j * v t j' k * w t k' i' =
        if j = j' ∧ k = k' ∧ i' = i then 1 else 0) → a ≤ r

theorem of_algorithm_bound {n m p a : ℕ}
    (lower : ∀ r, MMRank.ExactAlgorithm ℂ (Fin n) (Fin m) (Fin p) (Fin r) → a ≤ r) :
    Claim n m p a := by
  rintro r ⟨u,v,w,h⟩
  apply lower r
  refine ⟨⟨fun t => of (u t),fun t => of (v t),fun t => of (w t)⟩,?_⟩
  intro A B
  ext k' i'
  simp only [MMRank.Coefficients.evaluate, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, trace, diag_apply, mul_apply, of_apply]
  symm
  calc
    _ = ∑ t, ∑ i, ∑ j, ∑ s, ∑ k,
        (u t i j * v t s k * w t k' i') * A j i * B k s := by
      apply Finset.sum_congr rfl
      intro t _
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    _ = ∑ i, ∑ j, ∑ s, ∑ k,
        (∑ t, u t i j * v t s k * w t k' i') * A j i * B k s := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = _ := by
      simp only [h]
      simp [ite_and, Finset.sum_ite_irrel, mul_comm]

theorem lower39 : Claim 4 4 4 39 := by
  apply of_algorithm_bound
  intro r alg
  simpa only [Fintype.card_fin] using Rank39.square_bound alg

end
end MatrixRankCertificate
#print axioms MatrixRankCertificate.lower39
