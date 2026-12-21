module

public import FullSupport
public import RowKernel

@[expose] public section

/-! Numerical restrictions on hypothetical formulas with 36 products. -/
namespace Projection44
open Matrix Module MMRank
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K) (J : Chart K)

theorem full_strict (hη : η ≠ 0) (hreg : regular a η)
    (hnz : ∀ m ∈ Rank344.M a η, ∀ y ∈ B0 a η, m*y = 0 → m = 0 ∨ y = 0) :
    61 + 8 * finrank K (Rank344.E a η) ≤ 3 * Fintype.card I := by
  let S := a.toCoefficients.physicalContractionSpan η Set.univ
  have mem (i : I) : contraction a η (1 : M4 K) i ∈ S := by
    have eq : contraction a η (1 : M4 K) i = a.toCoefficients.physicalContraction η i := by
      apply LinearMap.ext
      intro T
      change a.toCoefficients.physicalContraction η i (T*1) = _
      rw [Matrix.mul_one]
    rw [eq]
    exact Submodule.subset_span ⟨⟨i,Set.mem_univ _⟩,rfl⟩
  have small := line_kernel_small a η 1 hη hreg 1 (Matrix.one_mul _) hnz S mem
  rw [Fintype.card_fin] at small
  have dim : finrank K (M4 K) = 4*4 := by simp [M4,Module.finrank_matrix]
  have bound := strict_dimension 4 dim dim
    (matrixTracePairing (K := K) (P := Fin 4) (S := Fin 4))
    matrixTracePairing_injective (Rank344.Phys a η) S η hη
    (a.trace_separable_mem_physicalContractionSpan η)
    (a.conductorPhysicalSpace_separable_mem η hη Set.univ (by intros; trivial)) small
  rw [Rank344.dim_phys] at bound
  have cap := a.toCoefficients.finrank_physicalContractionSpan_le η Set.univ
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at cap
  exact bound.trans (Nat.mul_le_mul_left 3 cap)

theorem projected_strict (hη : η ≠ 0) (hreg : regular a η)
    (R : Test K) (hR : J*R=1)
    (hnz : ∀ m ∈ Rank344.M a η, ∀ y ∈ B0 a η, m*y = 0 → m = 0 ∨ y = 0) :
    46 + 8 * finrank K (projected a η J) ≤ 3 * finrank K (restricted a η J) := by
  have mem (i : I) : contraction a η J i ∈ restricted a η J := by
    exact ⟨a.toCoefficients.physicalContraction η i,
      Submodule.subset_span ⟨⟨i,Set.mem_univ _⟩,rfl⟩,rfl⟩
  have small := line_kernel_small a η J hη hreg R hR hnz (restricted a η J) mem
  rw [Fintype.card_fin] at small
  have hX : finrank K (Test K) = 4*3 := by simp [Test,Module.finrank_matrix]
  have hY : finrank K (Chart K) = 4*3 := by simp [Chart,Module.finrank_matrix]
  exact strict_dimension 3 hX hY
    (matrixTracePairing (K := K) (P := Fin 3) (S := Fin 4))
    matrixTracePairing_injective (projected a η J) (restricted a η J) η hη
    (all_separated a η J R hR) (all_directions a η J hη) small

theorem numerical [Infinite K] (hn : ∀ i, a.V i ≠ 0) (hη : η ≠ 0)
    (hgen : MatrixColumnGeneric a.U η) (hreg : regular a η)
    (R : Test K) (hR : J*R=1)
    (h1 : (1 : I → K) ∈ M3 a η J)
    (hnz : ∀ m ∈ Rank344.M a η, ∀ y ∈ B0 a η, m*y = 0 → m = 0 ∨ y = 0)
    (hr : Fintype.card I = 36) :
    finrank K (Rank344.E a η) ≤ 5 ∧ finrank K (Rank344.D a η) ≤ 2 ∧
    3 * finrank K (D3 a η J) + 8 * finrank K (projected a η J) ≤ 56 := by
  have hf := full_strict a η hη hreg hnz
  have he : finrank K (Rank344.E a η) ≤ 5 := by omega
  have hd : finrank K (Rank344.D a η) ≤ 2 := by
    by_cases h : 0 < finrank K (Rank344.D a η)
    · have hl := full_growth a hn η hη (M_sub a η J h1) hgen (by omega) h
      omega
    · omega
  refine ⟨he,hd,?_⟩
  obtain ⟨m,hm,hspan⟩ := fourth a η J hη (rows_inj J R hR)
  have ht := finrank_range_add_le_of_injective (tests a η J) (enlarged a η J m).range.subtype
    (enlarged a η J m).range.subtype_injective
  rw [tests_range,Module.finrank_fintype_fun_eq_card] at ht
  have lo := projected_strict a η J hη hreg R hR hnz
  have hi := enlarged_cap a η J hη m hm
  have size := enlarged_size a η J m hspan
  omega

theorem possibilities [IsAlgClosed K] (hn : ∀ i, a.V i ≠ 0) (hη : η ≠ 0)
    (hgen : MatrixColumnGeneric a.U η) (hreg : regular a η)
    (R : Test K) (hR : J*R=1) (hg : Generic a η J)
    (h1 : (1 : I → K) ∈ M3 a η J)
    (hnz : ∀ m ∈ Rank344.M a η, ∀ y ∈ B0 a η, m*y = 0 → m = 0 ∨ y = 0)
    (hr : Fintype.card I = 36) :
    6 ≤ finrank K (Z3 a η J) ∧
    (finrank K (Z3 a η J) = 6 →
      finrank K (D3 a η J) = 6 ∧ finrank K (projected a η J) = 4 ∧
      finrank K (E3 a η J) = 8) := by
  obtain ⟨_,_,hb⟩ := numerical a η J hn hη hgen hreg R hR h1 hnz hr
  have hi := rows_inj J R hR
  obtain ⟨lo,hz⟩ := budget a η J hη hi h1 hnz
  have hd : 2 ≤ finrank K (D3 a η J) := by omega
  have hgrowth := growth a η J hη hgen hi hg h1 (by omega) (by omega)
  have hquot := quotient_bound a η J R hR
  omega

end
end Projection44
