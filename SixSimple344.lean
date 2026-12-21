module

public import HighBounds344

@[expose] public section

/-! Every nonzero simple test has at least six active labels. -/
namespace Rect33
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Rect K I) (η : V K) (hr : Fintype.card I = 32) (n : Normal a η)

include hr n
theorem six_simple (p : Three K) (b : V K) (pn : p ≠ 0) (bn : b ≠ 0) :
    6 ≤ (support a (vecMulVec p b)).ncard := by
  let C := vecMulVec p b
  let G := support a C
  have hc : C ∈ a.toCoefficients.supportedTests G :=
    (Coefficients.mem_supportedTests _ _ _).mpr (fun _ h => not_not.mp h)
  have m : 4 ≤ G.ncard := by
    by_contra! h
    rw [unsupported a G (by rwa [Fintype.card_fin])] at hc
    exact ((outerProduct_eq_zero_iff p b).mp hc).elim pn bn
  have lu : 5 ≤ finrank K (Submodule.span K (a.U '' G)) := by
    have sub := a.fixedColumnSpace_le_span_of_gamma_supported G p b bn
      (fun _ h => not_not.mp h)
    by_contra! small
    have eq := Submodule.eq_of_le_of_finrank_le sub (by
      rw [finrank_fixedColumnSpace pn,Fintype.card_fin]
      exact Nat.le_of_lt_succ small)
    have col (i : I) (hi : i ∈ G) :
        (a.U i).transpose ∈ matricesInto (S:=Fin 4) (Submodule.span K {p}) :=
      (transpose_mem_matricesInto_span_iff p _).mpr (eq.ge (Submodule.subset_span ⟨i,hi,rfl⟩))
    have hi := (column_line a hr η n _ G col (finrank_span_singleton pn)).2
    omega
  have lv : 5 ≤ finrank K (Submodule.span K (a.V '' G)) := by
    have mem : b ∈ a.toCoefficients.supportedTestImage G := by
      obtain ⟨x,hx⟩ := exists_dotProduct_eq_one p pn
      apply (le_iSup (fun D : a.toCoefficients.supportedTests G =>
        D.val.vecMulLinear.range) ⟨C,hc⟩)
      exact ⟨x,by change x ᵥ* vecMulVec p b = b; rw [vecMul_vecMulVec,hx,one_smul]⟩
    have le := (Submodule.span_singleton_le_iff_mem _ _).mpr mem
    have sub : matricesInto (S:=Fin 4) (Submodule.span K {b}) ≤ Submodule.span K (a.V '' G) := by
      intro Y hy
      apply a.matricesInto_supportedTestImage_le_span G
      exact (mem_matricesInto _ _).mpr (((mem_matricesInto _ _).mp hy).trans le)
    by_contra! small
    have eq := Submodule.eq_of_le_of_finrank_le sub (by
      rw [finrank_matricesInto,Fintype.card_fin,finrank_span_singleton bn]
      exact Nat.le_of_lt_succ small)
    have hi := second_row_line a hr (Submodule.span K {b}) G
      (fun i hi => eq.ge (Submodule.subset_span ⟨i,hi,rfl⟩)) (finrank_span_singleton bn)
    omega
  have count := slice_inequality a G p b pn bn hc
  rw [Fintype.card_fin] at count
  change finrank K (Submodule.span K (a.U '' G)) +
    finrank K (Submodule.span K (a.V '' G)) ≤ G.ncard + 4 at count
  change 6 ≤ G.ncard
  omega

end
end Rect33

#print axioms Rect33.six_simple

