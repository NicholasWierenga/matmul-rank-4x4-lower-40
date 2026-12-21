module

public import FreeNormal40

@[expose] public section

/-! Establish the uniform full-matrix row estimate without restricting
the row to a previously chosen three-dimensional chart. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K : Type*} [Field K]
variable {I : Type*} [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K}
variable {S : Set (V K)} {f g r s : V K} {n : ℕ}
open Square39.Full

theorem unprojected_row (a : Square K I) (η u : V K) (i : I) :
    onRow u (gen a η i) = words a η u i • a.V i := by
  apply Full.matrix_ext
  intro x
  rw [Full.onRow_apply,Full.gen,Coefficients.physicalContraction_apply,vecMulVec_mulVec,
    op_smul_eq_smul,mulVec_smul,smul_mulVec,words_apply]

theorem all_rows (p : Prepared a η) (u : V K) (un : u ≠ 0) :
    (space a η).map (onRow u) = ⊤ := by
  by_contra hn
  obtain ⟨B,hB,ann⟩ := exists_nonzero_trace_annihilator _ hn
  have into : B ∈ matricesInto (S := Fin 4) (coordinateHyperplane η) := by
    obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ un
    apply (mem_matricesInto _ _).mpr
    rintro _ ⟨s,rfl⟩
    have h := ann _ (Submodule.mem_map_of_mem (a.trace_separable_mem_physicalContractionSpan η (vecMulVec x s)))
    rw [Full.sep_row,vecMul_vecMulVec,dotProduct_comm u x,hx,one_smul,vecMulVec_mul,
      trace_vecMulVec] at h
    change η ⬝ᵥ (s ᵥ* B) = 0
    simpa only [dotProduct_comm (s ᵥ* B) η] using h
  have hz : words a η u * a.toCoefficients.beta B = 0 := by
    funext i
    have h := ann _ (Submodule.mem_map_of_mem (Full.member a η i))
    rw [unprojected_row,Matrix.smul_mul,trace_smul,smul_eq_mul] at h
    exact h
  rcases p.hnz _ (words_mem a η u) _ ⟨B,into,rfl⟩ hz with h|h
  · exact un (words_injective a η p.hη (h.trans (map_zero _).symm))
  · exact hB (a.beta_injective (h.trans (map_zero _).symm))

theorem physical_row_cap (p : Prepared a η) (hr : Fintype.card I ≤ 39) :
    rowCap (Phys a η) := by
  intro u un
  let G := space a η
  let g := (onRow u).domRestrict G
  let _ : AddCommGroup G := Submodule.addCommGroup (R := K) (M := Full.PhysMap K) G
  have rang : g.range = ⊤ := (LinearMap.range_domRestrict _ _).trans (all_rows p u un)
  have dim := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥G) (V₂ := M4 K) g
  rw [rang,finrank_top,show finrank K (M4 K) = 16 by simp [M4,Module.finrank_matrix]] at dim
  have cap := a.toCoefficients.finrank_physicalContractionSpan_le η Set.univ
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at cap
  have top : finrank K G ≤ 39 := cap.trans hr
  have lo : 12 + 3 * finrank K ((Full.rowEval u).domRestrict (Phys a η)).ker ≤
      finrank K (g.ker.map G.subtype) := by
    apply Full.row_sep_lower η u _ _ p.hη
    · intro C hc
      refine ⟨⟨_,a.trace_separable_mem_physicalContractionSpan η C⟩,?_,rfl⟩
      change onRow u (separableMap matrixTracePairing η C) = 0
      rw [Full.sep_row,hc,vecMulVec_zero]
    · intro C hm hc θ
      refine ⟨⟨_,a.conductorPhysicalSpace_separable_mem η p.hη Set.univ (by intros; trivial)
        C hm θ⟩,?_,rfl⟩
      change onRow u (separableMap matrixTracePairing θ C) = 0
      rw [Full.sep_row,hc,vecMulVec_zero]
  rw [Submodule.finrank_map_subtype_eq] at lo
  omega

theorem good_normal [Infinite K] (A : Data a η S n)
    (h : 5 ≤ finrank K (E a η)) : ∃ f ∈ S, isFree (Phys a η) f := by
  rw [← Rank344.dim_phys] at h
  have cap := physical_row_cap A.win.prep A.size.le
  obtain ⟨f,hf,fr⟩ := meet_open S _ A.win.line (free_open (Phys a η))
    A.win.live (exists_free _ cap h)
  exact ⟨f,hf,fr⟩

end
end Length39.Small

#print axioms Length39.Small.physical_row_cap
#print axioms Length39.Small.good_normal



