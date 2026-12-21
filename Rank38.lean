module

public import SixDirections
public import GoodRow

@[expose] public section

/-! Field-independent exact 4 by 4 matrix multiplication needs at
least 38 scalar multiplications of linear forms. -/
namespace Rank38
open MMRank Module Projection44 Matrix
variable {K I : Type*} [Field K] [Fintype I]

noncomputable def evaluatedRows (a : Square K I) (η : V K) (J : Chart K) :
    P3 K →ₗ[K] projected a η J →ₗ[K] V K :=
  (rowLinearEquiv.toLinearMap.comp (projected a η J).subtype).flip

theorem evaluatedRows_apply (a : Square K I) (η : V K) (J : Chart K) (u : P3 K) :
    evaluatedRows a η J u = evalH a η J u := by
  apply LinearMap.ext
  intro C
  change rowLinearEquiv C.val u = _
  rw [rowLinearEquiv_apply,vecMulLinear_apply]
  rfl

private theorem kernel_bound {k s d : ℕ} (hl : 24 + 3*k ≤ s) (hh : s+d ≤ 36)
    (hd : d = 4) : k ≤ 2 := by omega

theorem exclude37 [IsAlgClosed K] (a : Square K I) (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 37) : False := by
  obtain ⟨b,η,J,R,f,rd,hz,hd,hb⟩ := reduce_high a hn hr
  have fr := rd.core
  have d4 := d_four b η J R f rd hr hd hb
  obtain ⟨sum,_⟩ := budget b η J fr.hη (rows_inj _ _ fr.hR) fr.h1 fr.hnz
  have z6 : finrank K (Z3 b η J) = 6 := by omega
  have modl : Model (family b η J) (evaluatedRows b η J) := by
    refine ⟨by simp [P3],by simp [V],?_,?_,?_,good_row b η J R fr z6 hr,?_,?_⟩
    · intro C
      exact joint b η J fr.hη (show rowLinearEquiv C.val ∈ H b η J from ⟨C.val,C.property,rfl⟩)
    · exact fun _ _ he => Subtype.ext (rowLinearEquiv.injective he)
    · exact fixed_impossible b η J rd.nonzero R fr hr.le z6.ge hd
    · intro u hu
      rw [evaluatedRows_apply]
      have low := row_cap b η J R fr u hu
      have high := restricted_cap b η J R f rd hr
      exact kernel_bound low high d4
    · intro u hu hk
      rw [evaluatedRows_apply] at hk
      exact d4.symm.trans_lt (Y_gap b η J R f rd hr (by omega) u hu hk)
  exact model_impossible modl

theorem square_bound (a : Square K I) : 38 ≤ Fintype.card I :=
  a.length_gt_of_no_normalized_algClosure (by decide) (by decide) 37
    (fun b h => exclude37 b h.nonzero_terms (Fintype.card_fin 37))

theorem square_length_ge_38
    (left right : I → (Matrix (Fin 4) (Fin 4) K →ₗ[K] K))
    (out : I → Matrix (Fin 4) (Fin 4) K)
    (h : ∀ A B, A * B = ∑ i, (left i A * right i B) • out i) :
    38 ≤ Fintype.card I := by
  obtain ⟨a⟩ := Rank344.from_linear_forms left right out h
  exact square_bound a

end Rank38

#print axioms Rank38.square_length_ge_38
