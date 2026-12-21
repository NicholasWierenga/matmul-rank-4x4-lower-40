module

public import TwoRows

@[expose] public section

/-! The span of the physical contractions on a row plane has
dimension at most eight plus the product with the second word
space. The strict estimate leaves room for at most four projected
dimensions if the product has size at most fifteen. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

variable (η : V K) (J : PlaneMatrix K)
abbrev orth2 := coordinateOrthogonal (PM a η J * B0 a η)

theorem orth2_eval (y : orth2 a η J) (x : V K) (u : P2 K) :
    planeTests a η J y.val (vecMulVec x u) ∈ Submodule.span K {η} := by
  rw [← coordinateOrthogonal_involutive (Submodule.span K {η})]
  intro z hz
  have hη : η ⬝ᵥ z = 0 := hz _ (Submodule.subset_span (Set.mem_singleton _))
  have hb : a.toCoefficients.beta (vecMulVec x z) ∈ B0 a η := by
    refine ⟨_,(mem_matricesInto _ _).mpr ?_,rfl⟩
    rintro _ ⟨w,rfl⟩
    rw [vecMulLinear_apply,vecMul_vecMulVec]
    exact Submodule.smul_mem _ _ hη
  have e := y.property (planeWord a η J u * a.toCoefficients.beta (vecMulVec x z))
    (Submodule.mul_mem_mul ⟨u,rfl⟩ hb)
  change z ⬝ᵥ planeTests a η J y.val (vecMulVec x u) = 0
  rw [planeTests,Fintype.linearCombination_apply,LinearMap.sum_apply,dotProduct_sum]
  rw [← e]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply,dotProduct_smul,smul_eq_mul]
  change y.val i * (z ⬝ᵥ a.toCoefficients.physicalContraction η i (vecMulVec x u * J)) =
    (planeWord a η J u i * a.toCoefficients.beta (vecMulVec x z) i) * y.val i
  rw [vecMulVec_mul,Coefficients.physicalContraction_rankOne,planeWord_spec,mul_comm]

theorem orth2_cap (hη : η ≠ 0) :
    finrank K ((planeTests a η J).comp (orth2 a η J).subtype).range ≤ 8 := by
  classical
  have ht : ∀ f ∈ ((planeTests a η J).comp (orth2 a η J).subtype).range,
      f.range ≤ Submodule.span K {η} := by
    rintro _ ⟨w,rfl⟩ _ ⟨T,rfl⟩
    change planeTests a η J w.val T ∈ _
    induction T using Matrix.induction_on with
    | h_add X Y hX hY =>
      rw [map_add]
      exact Submodule.add_mem _ hX hY
    | h_std_basis i j c =>
      have he : Matrix.single i j c = c • Matrix.single i j (1 : K) := by simp
      rw [he,map_smul,Matrix.single_eq_single_vecMulVec_single]
      exact Submodule.smul_mem _ _ (orth2_eval a η J w _ _)
  have hb := Rank344.range_in_line_dim ht
  rw [finrank_span_singleton hη] at hb
  simpa only [PlaneTest,Module.finrank_matrix,Fintype.card_fin,finrank_self,Nat.mul_one] using hb

theorem plane_upper (hη : η ≠ 0) :
    finrank K (planeRestricted a η J) ≤ 8 + finrank K (PM a η J * B0 a η) := by
  have ht := finrank_range_add_le_of_injective (planeTests a η J) (orth2 a η J).subtype
    (orth2 a η J).subtype_injective
  rw [planeTests_range,Module.finrank_fintype_fun_eq_card] at ht
  have cap := orth2_cap a η J hη
  have hd : finrank K (orth2 a η J) = Fintype.card I - finrank K (PM a η J * B0 a η) :=
    finrank_coordinateOrthogonal _
  omega

private theorem physical_count {e b s a : ℕ} (h : 8+e ≤ 16+b)
    (ha : a ≤ 15) (low : 31+8*b ≤ 3*s) (high : s ≤ 8+a) : e ≤ 12 := by omega

theorem plane_physical (hη : η ≠ 0) (hreg : regular a η)
    (R : PlaneTest K) (hR : J*R=1)
    (hnz : ∀ m ∈ Rank344.M a η, ∀ y ∈ B0 a η, m*y = 0 → m = 0 ∨ y = 0)
    (ha : finrank K (PM a η J * B0 a η) ≤ 15) :
    finrank K (PE a η J) ≤ 12 := by
  have mem (i : I) : contraction a η J i ∈ planeRestricted a η J := by
    exact ⟨a.toCoefficients.physicalContraction η i,
      Submodule.subset_span ⟨⟨i,Set.mem_univ _⟩,rfl⟩,rfl⟩
  have small := line_kernel_small a η J hη hreg R hR hnz (planeRestricted a η J) mem
  rw [Fintype.card_fin] at small
  have hX : finrank K (PlaneTest K) = 4*2 := by simp [PlaneTest,Module.finrank_matrix]
  have hY : finrank K (PlaneMatrix K) = 4*2 := by simp [PlaneMatrix,Module.finrank_matrix]
  have low := strict_dimension 2 hX hY
    (matrixTracePairing (K := K) (P := Fin 2) (S := Fin 4))
    matrixTracePairing_injective (planeProjected a η J) (planeRestricted a η J) η hη
    (all_planeSep a η J R hR) (planeAll a η J hη) small
  have high := plane_upper a η J hη
  let g := mulLeftLinearMap (Fin 4) K J
  let T := planePhysical a η J
  have sur : Function.Surjective g := by
    intro C
    refine ⟨R*C,?_⟩
    change J * (R*C) = C
    rw [← Matrix.mul_assoc,hR,Matrix.one_mul]
  have size := finrank_range_add_le_of_injective g T.subtype T.subtype_injective
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,show finrank K (PlaneMatrix K) = 8 from hY,
    show finrank K (M4 K) = 16 by simp [M4,Module.finrank_matrix]] at size
  have dim : finrank K T = finrank K (PE a η J) :=
    finrank_conductorPhysicalSpace _ a.gamma_injective _
  have eq : (g.comp T.subtype).range = planeProjected a η J := LinearMap.range_domRestrict _ _
  rw [eq] at size
  exact dim.ge.trans (physical_count size ha low high)

end
end Square39
