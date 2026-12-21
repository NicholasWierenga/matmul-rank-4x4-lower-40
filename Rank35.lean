module

public import Saturation
public import Restriction

@[expose] public section

/-!
The lower bounds concern exact bilinear algorithms over an arbitrary field.
Zero terms are allowed. The publicly stated theorems use ordinary matrix
multiplication and unrestricted linear forms on the two inputs.
-/

namespace Rank344
open MMRank Matrix

variable {K I : Type*} [Field K] [Fintype I]

theorem lower444 (a : ExactAlgorithm K (Fin 4) (Fin 4) (Fin 4) I) :
    35 ≤ Fintype.card I := by
  have h := column_step (n := 3) (k := 31) a
    (fun b => lower344 b rfl rfl rfl)
  simpa only [Fintype.card_fin] using h

theorem from_linear_forms {m n p : ℕ}
    (left : I → (Matrix (Fin m) (Fin n) K →ₗ[K] K))
    (right : I → (Matrix (Fin n) (Fin p) K →ₗ[K] K))
    (out : I → Matrix (Fin m) (Fin p) K)
    (h : ∀ A B, A * B = ∑ i, (left i A * right i B) • out i) :
    Nonempty (ExactAlgorithm K (Fin p) (Fin n) (Fin m) I) := by
  choose U hu using fun i => (exists_unique_trace_representation (right i)).exists
  choose V hv using fun i => (exists_unique_trace_representation (left i)).exists
  refine ⟨⟨⟨U,V,out⟩,?_⟩⟩
  intro B A
  change A * B = ∑ i, (trace (U i * B) * trace (V i * A)) • out i
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [hu i B, hv i A, trace_mul_comm A, trace_mul_comm B, mul_comm]

theorem rectangular_length_ge_31
    (left : I → (Matrix (Fin 3) (Fin 4) K →ₗ[K] K))
    (right : I → (Matrix (Fin 4) (Fin 4) K →ₗ[K] K))
    (out : I → Matrix (Fin 3) (Fin 4) K)
    (h : ∀ A B, A * B = ∑ i, (left i A * right i B) • out i) :
    31 ≤ Fintype.card I := by
  obtain ⟨a⟩ := from_linear_forms left right out h
  exact lower344 a.rotate.rotate rfl rfl rfl

theorem square_length_ge_35
    (left right : I → (Matrix (Fin 4) (Fin 4) K →ₗ[K] K))
    (out : I → Matrix (Fin 4) (Fin 4) K)
    (h : ∀ A B, A * B = ∑ i, (left i A * right i B) • out i) :
    35 ≤ Fintype.card I := by
  obtain ⟨a⟩ := from_linear_forms left right out h
  exact lower444 a

end Rank344

#print axioms Rank344.rectangular_length_ge_31
#print axioms Rank344.square_length_ge_35
