module

public import Exclude38

@[expose] public section

/-! Exact multiplication of four-by-four matrices over any
field needs at least 39 products of pairs of linear forms. -/
namespace Rank39
open MMRank Module Projection44 Matrix
variable {K I : Type*} [Field K] [Fintype I]

theorem square_bound (a : Square K I) : 39 ≤ Fintype.card I :=
  a.length_gt_of_no_normalized_algClosure (by decide) (by decide) 38
    (fun b h => exclude38 b h.nonzero_terms (Fintype.card_fin 38))

theorem square_length_ge_39
    (left right : I → (Matrix (Fin 4) (Fin 4) K →ₗ[K] K))
    (out : I → Matrix (Fin 4) (Fin 4) K)
    (h : ∀ A B, A * B = ∑ i, (left i A * right i B) • out i) :
    39 ≤ Fintype.card I := by
  obtain ⟨a⟩ := Rank344.from_linear_forms left right out h
  exact square_bound a

end Rank39

#print axioms Rank39.square_length_ge_39
