module

public import Single344
public import Evaluation344

@[expose] public section

/-! At a generic two-dimensional subspace of first directions,
every nonzero direction has no supported tests on the missing labels. -/
namespace Rect33
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
open scoped Classical
variable (a : Rect K I) (η : V K)

abbrev firstPoints (G : Set I) :=
  (Submodule.span K (a.U '' G)).map ((Matrix.mulVecBilin K K).flip η)

theorem wide_choice [Infinite K] : ∃ q : Three K, q ≠ 0 ∧
    ∀ G : Set I, finrank K (firstPoints a η G) ≤ 2 → q ∉ firstPoints a η G := by
  let Bad := {G : Set I // finrank K (firstPoints a η G) ≤ 2}
  let F (G : Bad) := firstPoints a η G.val
  have proper (G : Bad) : F G ≠ ⊤ := by
    intro eq
    have h : finrank K (F G) ≤ 2 := G.property
    rw [eq,finrank_top,show finrank K (Three K) = 3 by simp [Three]] at h
    omega
  obtain ⟨q,hq⟩ := Submodule.exists_forall_notMem_of_forall_ne_top F proper
  refine ⟨q,?_,fun G h => hq ⟨G,h⟩⟩
  intro e
  let E : Bad := ⟨∅,by rw [firstPoints,Set.image_empty,Submodule.span_empty,Submodule.map_bot,finrank_bot];decide⟩
  exact hq E (e.symm ▸ (F E).zero_mem)

variable (hr : Fintype.card I = 32) (n : Normal a η) (z : 7 ≤ finrank K (Z a η))
include hr n z


theorem missing_plane (u : Three K) (un : u ≠ 0) (G : Set I)
    (miss : ∀ i ∈ G, rectWord a η u i = 0) (non : a.toCoefficients.supportedTests G ≠ ⊥) :
    firstPoints a η G = coordinateHyperplane u := by
  have sub : firstPoints a η G ≤ coordinateHyperplane u := by
    rw [firstPoints,Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change u ⬝ᵥ points a η i = 0
    rw [← rectWord_value,miss i hi]
  have hu : finrank K (coordinateHyperplane u) = 2 := by have := hyper_dim u un;omega
  apply Submodule.eq_of_le_of_finrank_le sub
  rw [hu]
  by_contra! small
  have kr : finrank K (response a η u).ker ≤ 1 := by
    rw [response_kernel]
    have hf : finrank K (coordinateHyperplane η) = 3 := by have := hyper_dim η n.nonzero;omega
    exact capacity _ (a.secondConductorIntoFamily_nz η n.nonzero n.one n.nz)
      (show finrank K (V K) = 4 by simp [V]) hf z u un
  have row := (Submodule.finrank_mono (off_rows a η u G miss)).trans kr
  have pos := (Submodule.one_le_finrank_iff.mpr non).trans (image_capacity a G row).1
  let H := firstPoints a η G
  have le := matrixColumnCore_le_evaluation (Submodule.span K (a.U '' G)) η n.nonzero
  have smallH : finrank K H ≤ 1 := Nat.le_of_lt_succ small
  have eq := Submodule.eq_of_le_of_finrank_le le (smallH.trans pos)
  have d : finrank K H = 1 := le_antisymm smallH (pos.trans (Submodule.finrank_mono le))
  have cols (i : I) (hi : i ∈ G) : (a.U i).transpose ∈ matricesInto (S := Fin 4) H := by
    have mem : a.U i *ᵥ η ∈ H := ⟨_,Submodule.subset_span ⟨i,hi,rfl⟩,rfl⟩
    apply (mem_matricesInto _ _).mpr
    rintro _ ⟨v,rfl⟩
    rw [vecMulLinear_apply,vecMul_transpose]
    exact eq.le (n.gen G i hi (eq.ge mem) v)
  exact non (column_line a hr η n H G cols d).1

theorem nonsupport [Infinite K] : ∃ H : Submodule K (Three K), finrank K H = 2 ∧
    ∀ u ∈ H, u ≠ 0 → a.toCoefficients.supportedTests (missing a η u) = ⊥ := by
  obtain ⟨q,qn,hq⟩ := wide_choice a η
  refine ⟨coordinateHyperplane q,Nat.add_right_cancel (show finrank K (coordinateHyperplane q) + 1 = 2+1 from hyper_dim q qn),?_⟩
  intro u hu un
  by_contra h
  have eq := missing_plane a η hr n z u un (missing a η u) (fun _ hi => hi) h
  apply hq (missing a η u) (by rw [eq];have := hyper_dim u un;omega)
  rw [eq]
  change u ⬝ᵥ q = 0
  rw [dotProduct_comm]
  exact hu

end
end Rect33

#print axioms Rect33.nonsupport

