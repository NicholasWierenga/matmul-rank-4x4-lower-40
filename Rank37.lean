module

public import FullImage

@[expose] public section

/-! Exact four by four matrix multiplication over every field needs
at least 37 scalar multiplications of linear forms. -/
namespace Projection44
open MMRank Matrix Module

variable {K I : Type*} [Field K] [Fintype I]

theorem exclude36 [IsAlgClosed K] (a : Square K I) (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 36) : False := by
  obtain ⟨b,η,prep⟩ := prepare a hn
  obtain ⟨c,J,R,f,A,fr,hdir,hf,hw,hA,off⟩ := final_chart b η prep hr
  obtain ⟨_,hd,hb,he⟩ := dimensions c η J R fr hr
  have live := support_D c η J R fr.hR he hb f hf hw
  have hi := rows_inj J R fr.hR
  have inj := word_injective c η J fr.hη hi
  have hm : finrank K (M3 c η J) = 3 := by
    rw [M3,LinearMap.finrank_range_of_inj inj]
    simp [P3]
  have nz := nozero c η J fr.hη fr.hgen hi fr.hg fr.h1 hr.le
  have heq : finrank K (M3 c η J * D3 c η J) = finrank K (D3 c η J) + 2 := by
    rw [hd]
    exact he
  have big : finrank K (D3 c η J) + 4 ≤ (c.U '' {i | active (D3 c η J) i}).ncard := by
    have hall : {i | active (D3 c η J) i} = Set.univ := Set.eq_univ_of_forall live
    rw [hall,Set.image_univ,hd]
    exact le_trans (by decide : 6 + 4 ≤ 16) (many_labels c)
  obtain ⟨N,le,h2,h4,activeN⟩ := shorten (M3 c η J) hm fr.h1 c.U
    (distinguish c η J R fr hdir hr.le) A hA (D3 c η J) (by omega) nz heq
    (fun i _ => live i) big
  have hv (u : P3 K) (i : I) : word c η J u i = u ⬝ᵥ evaluatedAt c η J i := by
    rw [value,evaluatedAt,dotProduct_mulVec u J]
  exact conic_contradiction _ _ off _ inj hv N h2 h4 activeN
    (fun m hm y hy => nz m hm y (le hy))

theorem square_bound (a : Square K I) : 37 ≤ Fintype.card I :=
  a.length_gt_of_no_normalized_algClosure (by decide) (by decide) 36
    (fun b h => exclude36 b h.nonzero_terms (Fintype.card_fin 36))

theorem square_length_ge_37
    (left right : I → (Matrix (Fin 4) (Fin 4) K →ₗ[K] K))
    (out : I → Matrix (Fin 4) (Fin 4) K)
    (h : ∀ A B, A * B = ∑ i, (left i A * right i B) • out i) :
    37 ≤ Fintype.card I := by
  obtain ⟨a⟩ := Rank344.from_linear_forms left right out h
  exact square_bound a

end Projection44

#print axioms Projection44.square_length_ge_37
