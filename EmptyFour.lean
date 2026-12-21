module

public import AfterEqual

@[expose] public section

/-! Even four labels cannot support a nonzero simple third test.
Equality in the first span count would put all four coefficient
matrices on a common column line. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

theorem empty_at_four [Infinite K] (hn : a.toCoefficients.NonzeroTerms) (hr : Fintype.card I = 38)
    (G : Set I) (small : G.ncard ≤ 4) (r : V K) (mem : r ∈ groupCore a G) : r = 0 := by
  classical
  by_contra rn
  obtain ⟨s,hs⟩ := exists_dotProduct_eq_one _ rn
  let T : V K →ₗ[K] M4 K := vecMulVecBilin K K r
  have inj : Function.Injective T := by
    intro x y e
    have h : s ᵥ* vecMulVec r x = s ᵥ* vecMulVec r y := congrArg (fun A => s ᵥ* A) e
    rwa [vecMul_vecMulVec,vecMul_vecMulVec,hs,one_smul,one_smul] at h
  have sub : T.range ≤ Submodule.span K (a.U '' G) := by
    rintro _ ⟨x,rfl⟩
    exact mem x
  have h := finrank_span_le_card (R:=K) (a.U '' G)
  rw [Set.toFinset_card,Set.fintypeCard_eq_ncard] at h
  have cap := h.trans ((Set.ncard_image_le (s:=G) (f:=a.U)).trans small)
  have eq := Submodule.eq_of_le_of_finrank_le sub
    (by rw [LinearMap.finrank_range_of_inj inj,finrank_fintype_fun_eq_card,Fintype.card_fin];exact cap)
  have cols (i : I) (hi : i ∈ G) :
      (a.U i).transpose ∈ matricesInto (S:=Fin 4) (Submodule.span K {r}) := by
    obtain ⟨x,hx⟩ := eq.ge (show a.U i ∈ Submodule.span K (a.U '' G) from
      Submodule.subset_span ⟨i,hi,rfl⟩)
    apply (mem_matricesInto _ _).mpr
    rintro _ ⟨v,rfl⟩
    rw [← hx,vecMulLinear_apply,vecMul_transpose]
    change vecMulVec r x *ᵥ v ∈ _
    rw [vecMulVec_mulVec,op_smul_eq_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  exact rn (core_empty a G (Square39.line_count a hn hr.le G _ (finrank_span_singleton rn) cols) r mem)

end
end High39
