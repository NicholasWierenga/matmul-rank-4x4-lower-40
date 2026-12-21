module

public import MMRank.CoefficientMaps
public import MMRank.LinearSubstitution
public import MMRank.TraceDuality

@[expose] public section

/-! Delete a column of the first input and eliminate one row of output tests. -/
namespace Rank344
open Matrix MMRank

universe u
variable {K Q S : Type*} {I : Type u} [Field K] [Fintype Q] [Fintype S] [Fintype I]

def pad {n : ℕ} : Matrix Q (Fin n) K →ₗ[K] Matrix Q (Fin (n+1)) K where
  toFun A := Matrix.of fun i j => Fin.cons (α := fun _ => K) 0 (A i) j
  map_add' A B := by
    ext i j
    cases j using Fin.cases <;> simp
  map_smul' a A := by
    ext i j
    cases j using Fin.cases <;> simp

def extendTest {n : ℕ} :
    (Matrix (Fin n) S K × (S → K)) →ₗ[K] Matrix (Fin (n+1)) S K where
  toFun p := Matrix.of fun i j => Fin.cons (α := fun _ => K) (p.2 j) (fun k => p.1 k j) i
  map_add' A B := by
    ext i j
    cases i using Fin.cases <;> simp
  map_smul' a A := by
    ext i j
    cases i using Fin.cases <;> simp

omit [Fintype Q] [Fintype S] in
theorem padded_product {n : ℕ} (A : Matrix Q (Fin n) K)
    (C : Matrix (Fin n) S K) (y : S → K) :
    pad A * extendTest (C,y) = A * C := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_succ, pad, extendTest]

theorem extend_trace {n : ℕ} (A : Matrix Q (Fin n) K) (B : Matrix S Q K)
    (C : Matrix (Fin n) S K) (y : S → K) :
    trace (C * B * A) = trace (extendTest (C,y) * B * pad A) := by
  rw [trace_mul_comm (C * B), trace_mul_comm (extendTest (C,y) * B),
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, padded_product]

theorem column_step [Nonempty Q] {n k : ℕ}
    (a : ExactAlgorithm K (Fin (n+1)) Q S I)
    (lower : ∀ {J : Type u} [Fintype J], ExactAlgorithm K (Fin n) Q S J →
      k ≤ Fintype.card J) :
    k + Fintype.card S ≤ Fintype.card I := by
  classical
  let f : I → (Matrix (Fin n) S K × (S → K)) →ₗ[K] K := fun i =>
    (LinearMap.proj i).comp (a.toCoefficients.gamma.comp extendTest)
  have sep : ∀ y, (∀ i, f i (0,y) = 0) → y = 0 := by
    intro y hy
    have h : a.toCoefficients.gamma (extendTest ((0 : Matrix (Fin n) S K),y)) =
        a.toCoefficients.gamma 0 := by
      rw [map_zero]
      exact funext hy
    have e := a.gamma_injective h
    funext j
    simpa [extendTest] using congrArg (fun C => C 0 j) e
  obtain ⟨G,L,hG,hL⟩ := exists_linear_substitution f sep
  let p : I → Matrix Q (Fin n) K →ₗ[K] K := fun i =>
    (LinearMap.proj i).comp (a.toCoefficients.alpha.comp pad)
  let q : I → Matrix (Fin n) S K →ₗ[K] K := fun i =>
    (f i).comp (LinearMap.prod (LinearMap.id) L)
  choose U hU using fun i => (exists_unique_trace_representation (p i)).exists
  choose W hW using fun i => (exists_unique_trace_representation (q i)).exists
  let d : Coefficients K (Fin n) Q S (↥(Gᶜ)) :=
    ⟨fun i => U i.val, fun i => a.V i.val, fun i => W i.val⟩
  have hd : d.TraceIdentity := by
    intro A B C
    rw [extend_trace A B C (L C), a.trace_identity]
    apply Finset.sum_congr_set (Gᶜ)
    · intro i _
      change p i A * trace (a.V i * B) * q i C =
        trace (U i * A) * trace (a.V i * B) * trace (W i * C)
      rw [hU,hW,trace_mul_comm A,trace_mul_comm C]
    · intro i hi
      have hz : trace (a.W i * extendTest (C,L C)) = 0 := hL i (by simpa using hi) C
      rw [hz,mul_zero]
  have hl := lower (J := ↥(Gᶜ)) ⟨d,d.isExact_iff_traceIdentity.mpr hd⟩
  have hc := G.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card] at hc
  have he : Fintype.card ↥(Gᶜ) = Gᶜ.ncard := Nat.card_eq_fintype_card.symm
  rw [he] at hl
  rw [Module.finrank_fintype_fun_eq_card] at hG
  omega

end Rank344
