module

public import Window

@[expose] public section

/-! The elementary upper bound relating projected contractions
to the product of the projected multiplier and second spaces. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)

variable (J : Chart K)
abbrev orth3 := coordinateOrthogonal (M3 a η J * B0 a η)

theorem orth3_eval (y : orth3 a η J) (x : V K) (u : P3 K) :
    tests a η J y.val (vecMulVec x u) ∈ Submodule.span K {η} := by
  rw [← coordinateOrthogonal_involutive (Submodule.span K {η})]
  intro z hz
  have hη : η ⬝ᵥ z = 0 := hz _ (Submodule.subset_span (Set.mem_singleton _))
  have hb : a.toCoefficients.beta (vecMulVec x z) ∈ B0 a η := by
    refine ⟨_,(mem_matricesInto _ _).mpr ?_,rfl⟩
    rintro _ ⟨w,rfl⟩
    rw [vecMulLinear_apply,vecMul_vecMulVec]
    exact Submodule.smul_mem _ _ hη
  have e := y.property (word a η J u * a.toCoefficients.beta (vecMulVec x z))
    (Submodule.mul_mem_mul ⟨u,rfl⟩ hb)
  change z ⬝ᵥ tests a η J y.val (vecMulVec x u) = 0
  rw [tests,Fintype.linearCombination_apply,LinearMap.sum_apply,dotProduct_sum]
  rw [← e]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply,dotProduct_smul,smul_eq_mul]
  change y.val i * (z ⬝ᵥ a.toCoefficients.physicalContraction η i (vecMulVec x u * J)) =
    (word a η J u i * a.toCoefficients.beta (vecMulVec x z) i) * y.val i
  rw [vecMulVec_mul,Coefficients.physicalContraction_rankOne,word_spec,mul_comm]

theorem orth3_cap (hη : η ≠ 0) :
    finrank K ((tests a η J).comp (orth3 a η J).subtype).range ≤ 12 := by
  classical
  have ht : ∀ f ∈ ((tests a η J).comp (orth3 a η J).subtype).range,
      f.range ≤ Submodule.span K {η} := by
    rintro _ ⟨w,rfl⟩ _ ⟨T,rfl⟩
    change tests a η J w.val T ∈ _
    induction T using Matrix.induction_on with
    | h_add X Y hX hY =>
      rw [map_add]
      exact Submodule.add_mem _ hX hY
    | h_std_basis i j c =>
      have he : Matrix.single i j c = c • Matrix.single i j (1 : K) := by simp
      rw [he,map_smul,Matrix.single_eq_single_vecMulVec_single]
      exact Submodule.smul_mem _ _ (orth3_eval a η J w _ _)
  have hb := Rank344.range_in_line_dim ht
  rw [finrank_span_singleton hη] at hb
  simpa only [Test,Module.finrank_matrix,Fintype.card_fin,finrank_self,Nat.mul_one] using hb

theorem chart_upper (hη : η ≠ 0) :
    finrank K (restricted a η J) ≤ 12 + finrank K (M3 a η J * B0 a η) := by
  have ht := finrank_range_add_le_of_injective (tests a η J) (orth3 a η J).subtype
    (orth3 a η J).subtype_injective
  rw [tests_range,Module.finrank_fintype_fun_eq_card] at ht
  have cap := orth3_cap a η J hη
  have hd : finrank K (orth3 a η J) = Fintype.card I - finrank K (M3 a η J * B0 a η) :=
    finrank_coordinateOrthogonal _
  omega


end
end Moving39
