module

public import FullReduction

@[expose] public section

/-! Rows of the observability matrix for a four-dimensional operator. -/
namespace Moving39
open Module MMRank Matrix Projection44 Polynomial
noncomputable section
variable {K : Type*} [Field K]

section
variable {R : Type*} [CommRing R]
def stepRow (M : M4 R) (f : V R) : ℕ → V R
  | 0 => f
  | n+1 => stepRow M f n ᵥ* M

def rows (M : M4 R) (f : V R) : M4 R :=
  Matrix.of fun i => stepRow M f i.val

theorem row_map {S : Type*} [CommRing S] (φ : R →+* S) (M : M4 R) (f : V R) (n : ℕ) (j : Fin 4) :
    φ (stepRow M f n j) = stepRow (M.map φ) (φ ∘ f) n j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [stepRow,stepRow,vecMul,vecMul,dotProduct,dotProduct,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,ih]
    rfl

end

def mark (T : V K →ₗ[K] End K (V K)) (f : V K) := (rows (T f).toMatrix' f).det

theorem mark_poly (T : V K →ₗ[K] End K (V K)) (f g : V K) :
    ∃ p : K[X], ∀ t : K, p.eval t = mark T (f+t • g) := by
  let M : M4 (K[X]) := Matrix.of fun i j =>
    Polynomial.C ((T f).toMatrix' i j) + X * Polynomial.C ((T g).toMatrix' i j)
  let v : V (K[X]) := fun i => Polynomial.C (f i) + X * Polynomial.C (g i)
  refine ⟨(rows M v).det,?_⟩
  intro t
  let φ := evalRingHom t
  have fm : M.map φ = (T (f+t • g)).toMatrix' := by
    ext i j
    change Polynomial.eval t (M i j) = _
    simp [M,LinearMap.toMatrix'_apply]
    exact mul_comm _ _
  have fv : φ ∘ v = f+t • g := by
    funext i
    change Polynomial.eval t (v i) = _
    simp [v]
    exact mul_comm _ _
  change φ (rows M v).det = _
  rw [RingHom.map_det,mark]
  apply congrArg Matrix.det
  ext i j
  exact (row_map φ M v i.val j).trans (by rw [fm,fv];rfl)

end
end Moving39
