module

public import Projected

@[expose] public section

/-!
Project the test matrices along J, keeping the full four-dimensional
normalizing-column codomain. The rank loss in this restriction is at least four.
The contraction argument adapts MMRank.PhysicalContractions by Andrey Ivanov.
-/
namespace Projection44
open MMRank Matrix Module
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K) (J : Chart K)

abbrev Test (K : Type*) := Matrix (Fin 4) (Fin 3) K

def restrictMap : (M4 K →ₗ[K] V K) →ₗ[K] Test K →ₗ[K] V K where
  toFun f := f.comp (mulRightLinearMap (Fin 4) K J)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

abbrev restricted :=
  (a.toCoefficients.physicalContractionSpan η Set.univ).map (restrictMap J)

theorem separated (C : M4 K) :
    separableMap matrixTracePairing η (J*C) ∈ restricted a η J := by
  refine ⟨_,a.trace_separable_mem_physicalContractionSpan η C,?_⟩
  apply LinearMap.ext
  intro N
  ext q
  change separableMap matrixTracePairing η C (N*J) q =
    separableMap matrixTracePairing η (J*C) N q
  rw [separableMap_apply,separableMap_apply,matrixTracePairing_apply,
    matrixTracePairing_apply,Matrix.mul_assoc]

theorem all_separated (R : Test K) (hR : J * R = 1) (C : Chart K) :
    separableMap matrixTracePairing η C ∈ restricted a η J := by
  have h := separated a η J (R*C)
  rwa [← Matrix.mul_assoc,hR,Matrix.one_mul] at h

theorem weighted (hη : η ≠ 0) (d : D3 a η J) (u v : P3 K)
    (x : V K) (θ z : V K) :
    ∑ i, (d.val i * a.toCoefficients.alpha (vecMulVec θ (u ᵥ* J)) i) *
      (z ⬝ᵥ a.toCoefficients.physicalContraction η i (vecMulVec x (v ᵥ* J))) =
      trace (vecMulVec x (v ᵥ* J) * first a η J d u) * (z ⬝ᵥ θ) := by
  calc
    _ = trace (vecMulVec x z * vecMulVec θ (u ᵥ* J) * first a η J d v) := by
      rw [trace_mul_comm (_ * _), ← Matrix.mul_assoc,a.trace_identity]
      apply Finset.sum_congr rfl
      intro i _
      have h := congrFun (gamma_first a η J d v) i
      change trace (a.W i * first a η J d v) = _ at h
      rw [Coefficients.physicalContraction_rankOne, h,Pi.mul_apply,word_spec]
      simp only [Coefficients.alpha,Coefficients.beta,traceCoordinates,
        LinearMap.coe_mk,AddHom.coe_mk]
      ring
    _ = _ := by
      simp only [vecMulVec_mul, vecMul_vecMulVec,smul_vecMul,trace_vecMulVec,
        dotProduct_smul,smul_eq_mul]
      rw [reciprocity a η J hη d v u]
      exact mul_comm _ _

theorem weighted_full (hη : η ≠ 0) (d : D3 a η J) (u : P3 K) (θ : V K) :
    ∑ i, (d.val i * a.toCoefficients.alpha (vecMulVec θ (u ᵥ* J)) i) •
       restrictMap J (a.toCoefficients.physicalContraction η i) =
      separableMap matrixTracePairing θ (J * first a η J d u) := by
  classical
  apply Matrix.ext_linearMap
  intro i j
  apply LinearMap.ext_ring
  ext q
  change (∑ i, (d.val i * a.toCoefficients.alpha (vecMulVec θ (u ᵥ* J)) i) •
      restrictMap J (a.toCoefficients.physicalContraction η i)) (Matrix.single i j 1) q =
    separableMap matrixTracePairing θ (J * first a η J d u) (Matrix.single i j 1) q
  have h := weighted a η J hη d u (Pi.single j 1) (Pi.single i 1) θ (Pi.single q 1)
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    restrictMap,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.comp_apply,mulRightLinearMap_apply,
    separableMap_apply,matrixTracePairing_apply, ← Matrix.mul_assoc,
    Matrix.single_eq_single_vecMulVec_single,vecMulVec_mul]
  simpa only [single_dotProduct,one_mul,vecMulVec_mul] using h

theorem all_directions (hη : η ≠ 0) (C : Chart K) (hc : C ∈ projected a η J)
    (θ : V K) :
    separableMap matrixTracePairing θ C ∈ restricted a η J := by
  obtain ⟨X,hX,rfl⟩ := hc
  change separableMap matrixTracePairing θ (J*X) ∈ restricted a η J
  rw [span_first] at hX
  induction hX using Submodule.span_induction with
  | mem Y h =>
    obtain ⟨⟨d,u⟩,rfl⟩ := h
    rw [← weighted_full a η J hη d u θ]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    apply Submodule.mem_map_of_mem
    exact Submodule.subset_span ⟨⟨i,Set.mem_univ i⟩,rfl⟩
  | zero => simp
  | add X Y _ _ hx hy =>
    rw [Matrix.mul_add,map_add]
    exact Submodule.add_mem _ hx hy
  | smul r X _ hx =>
    rw [Matrix.mul_smul,map_smul]
    exact Submodule.smul_mem _ _ hx

omit [Fintype I] in
theorem test_lower (H : Submodule K (Chart K)) (L : Submodule K (Test K →ₗ[K] V K))
    (hη : η ≠ 0)
    (h1 : ∀ C, separableMap matrixTracePairing η C ∈ L)
    (h2 : ∀ C ∈ H, ∀ θ : V K, separableMap matrixTracePairing θ C ∈ L) :
    12 + 3 * finrank K H ≤ finrank K L := by
  have h := finrank_le_of_separable_maps_and_line
    (matrixTracePairing (K := K) (P := Fin 3) (S := Fin 4))
    matrixTracePairing_injective H L η hη h1 h2
  simp only [Module.finrank_matrix, Fintype.card_fin, finrank_self, Nat.mul_one] at h
  exact h

theorem restrict_lower (hη : η ≠ 0) (R : Test K) (hR : J*R=1) :
    12 + 3 * finrank K (projected a η J) ≤ finrank K (restricted a η J) :=
  test_lower η (projected a η J) (restricted a η J) hη
    (all_separated a η J R hR) (all_directions a η J hη)

theorem quotient_bound (R : Test K) (hR : J*R=1) :
    finrank K (E3 a η J) ≤ finrank K (projected a η J) + 4 := by
  let f := mulLeftLinearMap (Fin 4) K J
  have sur : Function.Surjective f := by
    intro C
    refine ⟨R*C,?_⟩
    change J * (R*C) = C
    rw [← Matrix.mul_assoc,hR,Matrix.one_mul]
  have h := finrank_range_add_le_of_injective f (physical a η J).subtype
    (physical a η J).subtype_injective
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,
    show f.comp (physical a η J).subtype = f.domRestrict (physical a η J) from rfl,
    LinearMap.range_domRestrict] at h
  have p16 : finrank K (Matrix (Fin 4) (Fin 4) K) = 16 := by simp [Module.finrank_matrix]
  have p12 : finrank K (Matrix (Fin 3) (Fin 4) K) = 12 := by simp [Module.finrank_matrix]
  rw [p16,p12] at h
  have e : finrank K (physical a η J) = finrank K (E3 a η J) :=
    finrank_conductorPhysicalSpace _ a.gamma_injective _
  rw [e] at h
  change 12 + finrank K (E3 a η J) ≤ 16 + finrank K (projected a η J) at h
  omega

theorem restriction_loss (hη : η ≠ 0) :
    finrank K (restricted a η J) + 4 ≤ Fintype.card I := by
  let f := mulLeftLinearMap (Fin 4) K J
  let sep : M4 K →ₗ[K] (M4 K →ₗ[K] V K) := separableMap matrixTracePairing η
  let Qs := a.toCoefficients.physicalContractionSpan η Set.univ
  have inj : Function.Injective sep := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hη
    intro X Y h
    apply matrixTracePairing_injective
    apply LinearMap.ext
    intro T
    have ht := congrFun (DFunLike.congr_fun h T) i
    simp only [sep,separableMap_apply] at ht
    exact mul_right_cancel₀ hi ht
  have sub : f.ker.map sep ≤ Qs := by
    rintro _ ⟨C,_,rfl⟩
    exact a.trace_separable_mem_physicalContractionSpan η C
  have zer : f.ker.map sep ≤ (restrictMap J).ker := by
    rintro _ ⟨C,hc,rfl⟩
    have e : J*C = 0 := hc
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro N
    ext q
    change separableMap matrixTracePairing η C (N*J) q = 0
    rw [separableMap_apply,matrixTracePairing_apply,Matrix.mul_assoc,
      e,Matrix.mul_zero,trace_zero,zero_mul]
  have loss := finrank_map_add_le_of_le_ker (restrictMap J) Qs _ sub zer
  rw [← (Submodule.equivMapOfInjective sep inj f.ker).finrank_eq] at loss
  have hr := f.finrank_range_add_finrank_ker
  have hb := f.range.finrank_le
  simp only [Module.finrank_matrix,Fintype.card_fin,finrank_self,Nat.mul_one] at hr hb
  have cap := a.toCoefficients.finrank_physicalContractionSpan_le η Set.univ
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at cap
  have le : 4 ≤ finrank K f.ker := by omega
  exact (Nat.add_le_add_left le _).trans (loss.trans cap)

theorem physical_bound (hη : η ≠ 0) (R : Test K) (hR : J*R=1) :
    16 + 3 * finrank K (projected a η J) ≤ Fintype.card I := by
  have lo := restrict_lower a η J hη R hR
  have hi := restriction_loss a η J hη
  omega

end
end Projection44
