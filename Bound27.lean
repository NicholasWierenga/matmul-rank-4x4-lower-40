module

public import Selection334

@[expose] public section

/-! Every exact three-by-three by three-by-four bilinear multiplication
algorithm over any field uses at least 27 products of linear forms. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

theorem exclude26 [IsAlgClosed K] (a : Alg K I) (hr : Fintype.card I = 26) : False := by
  obtain ⟨s,hs,_⟩ := six_atoms a hr
  obtain ⟨t,ht,_⟩ := six_atoms a.reflect hr
  exact Six.impossible (a := a) ⟨s,hs⟩ ⟨t,ht⟩ hr

theorem lower334_27 (a : Alg K I) : 27 ≤ Fintype.card I :=
  a.length_gt_of_no_normalized_algClosure (by decide) (by decide) 26
    (fun b _ => exclude26 b (Fintype.card_fin 26))

theorem rectangular_length_ge_27
    (left : I → (Matrix (Fin 3) (Fin 3) K →ₗ[K] K))
    (right : I → (Matrix (Fin 3) (Fin 4) K →ₗ[K] K))
    (out : I → Matrix (Fin 3) (Fin 4) K)
    (h : ∀ A B, A * B = ∑ i, (left i A * right i B) • out i) :
    27 ≤ Fintype.card I := by
  obtain ⟨b⟩ := Rank344.from_linear_forms left right out h
  exact lower334_27 b.rotate

end
end Rank334

#print axioms Rank334.exclude26
#print axioms Rank334.lower334_27
#print axioms Rank334.rectangular_length_ge_27
