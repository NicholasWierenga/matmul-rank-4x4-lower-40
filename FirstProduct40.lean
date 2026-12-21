module

public import PhysicalRow40
public import PencilFaithful40
public import ComponentGrowth40

@[expose] public section

/-! First conductor estimates at length 39. The zero-divisor bound is
needed only on the three-dimensional multiplier space. On the full space
the connectivity estimate and the row kernel bound suffice. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {R : Test K} {f : V K}

theorem full_word_restricted (a : Square K I) (η : V K) (J : Chart K) :
    Rank344.D a η ≤ D3 a η J := by
  intro d hd
  exact mem_conductor.mpr fun _ hm => mem_conductor.mp hd _ (M_sub a η J hm)

theorem low_full (p : Prepared a η) (hr : Fintype.card I ≤ 39)
    (m : I → K) (hm : m ∈ Rank344.M a η) (mn : m ≠ 0)
    (off : ∀ d ∈ Rank344.D a η, m*d = 0) :
    finrank K (Rank344.E a η) ≤ 3 := by
  obtain ⟨A,hA,rfl⟩ := hm
  obtain ⟨u,hu⟩ := hyperplaneInput_surjective η p.hη ⟨A,hA⟩
  have e : (hyperplaneInput η u).val = A := congrArg Subtype.val hu
  have un : u ≠ 0 := by
    rintro rfl
    apply mn
    rw [← e,map_zero,Submodule.coe_zero,map_zero]
  have kill : Rank344.Phys a η ≤ (Full.rowEval u).ker := by
    rw [Rank344.Phys,a.conductorPhysicalSpace_eq_span_hyperplane η p.hη]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨w,v⟩,rfl⟩
    have zero : a.conductorMatrix (coordinateHyperplane η) w (hyperplaneInput η u) = 0 := by
      apply a.gamma_injective
      rw [a.gamma_conductorMatrix,e,map_zero]
      exact off w.val w.property
    change u ᵥ* a.conductorMatrix (coordinateHyperplane η) w (hyperplaneInput η v) = 0
    rw [a.conductorMatrix_hyperplane_reciprocity η p.hη w v u,zero,vecMul_zero]
  have cap := physical_row_cap p hr u un
  have all : ((Full.rowEval u).domRestrict (Rank344.Phys a η)).ker = ⊤ :=
    top_unique fun y _ => kill y.property
  rw [all,finrank_top,Rank344.dim_phys] at cap
  exact cap

theorem first_growth [Infinite K] (rect : RectBound K 3 33)
    (rd : Ready a η J R f) (hr : Fintype.card I = 39)
    (large : 4 ≤ finrank K (Rank344.E a η)) :
    finrank K (Rank344.D a η) + 3 ≤ finrank K (Rank344.E a η) := by
  have fr := rd.core
  have p := as_prepared rd
  have hm : finrank K (Rank344.M a η) = 4 := by
    rw [Rank344.M,a.finrank_alphaOn,show finrank K (coordinateHyperplane η) = 3 from
      Nat.add_right_cancel (hyper_dim _ p.hη),Fintype.card_fin]
  have three : finrank K (M3 a η J) = 3 := by
    rw [M3,LinearMap.finrank_range_of_inj (word_injective a η J fr.hη (rows_inj _ _ fr.hR))]
    simp [P3]
  have nz := projected_nozero a η J rect rd.nonzero fr.hη fr.hgen
    (rows_inj _ _ fr.hR) fr.hg fr.h1 hr.le
  by_contra! h
  obtain ⟨m,hm,mn,kill⟩ := small_growth (Rank344.M a η) a.toCoefficients.gamma.range
    (M3 a η J) (M_sub a η J) three
    (fun m hm x hx => nz _ hm _ (full_word_restricted a η J hx)) p.h1 hm
    (by change finrank K (Rank344.E a η) ≤ finrank K (Rank344.D a η) + 2; omega)
  have := low_full p hr.le m hm mn kill
  omega

theorem first_cap [Infinite K] (rect : RectBound K 3 33)
    (rd : Ready a η J R f) (hr : Fintype.card I = 39) :
    finrank K (Rank344.D a η) ≤ 4 ∧
    (finrank K (Rank344.D a η) = 4 → finrank K (Rank344.E a η) = 7) ∧
    (finrank K (Rank344.D a η) = 3 → 6 ≤ finrank K (Rank344.E a η)) ∧
    (finrank K (Rank344.D a η) = 2 → 5 ≤ finrank K (Rank344.E a η)) := by
  have fr := rd.core
  have high := full_strict a η fr.hη fr.hreg fr.hnz
  by_cases hd : Rank344.D a η = ⊥
  · rw [hd,finrank_bot]
    omega
  have nz := projected_nozero a η J rect rd.nonzero fr.hη fr.hgen
    (rows_inj _ _ fr.hR) fr.hg fr.h1 hr.le
  have three : finrank K (M3 a η J) = 3 := by
    rw [M3,LinearMap.finrank_range_of_inj (word_injective a η J fr.hη (rows_inj _ _ fr.hR))]
    simp [P3]
  have lo := coordinate_product_growth_of_noZeroDivisors (M3 a η J) (Rank344.D a η)
    (Submodule.one_le_finrank_iff.mp (by omega)) hd
    (fun m hm x hx => nz _ hm _ (full_word_restricted a η J hx))
  have inc : M3 a η J * Rank344.D a η ≤ Rank344.E a η :=
    Submodule.mul_le.mpr fun _ hm _ hw => Submodule.mul_mem_mul (M_sub a η J hm) hw
  have := Submodule.finrank_mono inc
  by_cases big : 4 ≤ finrank K (Rank344.E a η)
  · have := first_growth rect rd hr big
    omega
  omega

end
end Length39.Small

#print axioms Length39.Small.first_cap
