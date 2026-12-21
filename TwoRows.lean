module

public import NoModule39

@[expose] public section

/-! Two-row restriction of the physical contraction argument of
MMRank, retaining all four output directions. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

abbrev P2 (K : Type*) := Fin 2 → K
abbrev PlaneMatrix (K : Type*) := Matrix (Fin 2) (Fin 4) K


variable (a : Square K I) (η : V K) (J : PlaneMatrix K)

def planeWord : P2 K →ₗ[K] (I → K) :=
  a.toCoefficients.alpha.comp ((vecMulVecBilin K K η).comp J.vecMulLinear)

abbrev PM := (planeWord a η J).range

abbrev PD := conductor a.toCoefficients.gamma.range (PM a η J)

abbrev PE := PM a η J * PD a η J
abbrev planePhysical := conductorPhysicalSpace a.toCoefficients.gamma (PM a η J)
abbrev planeProjected := (planePhysical a η J).map (mulLeftLinearMap (Fin 4) K J)

theorem planeWord_spec (u : P2 K) :
    planeWord a η J u = a.toCoefficients.alpha (vecMulVec η (u ᵥ* J)) := rfl

theorem PM_sub : PM a η J ≤ Rank344.M a η := by
  rintro _ ⟨u,rfl⟩
  exact ⟨_,(hyperplaneInput η (u ᵥ* J)).property,rfl⟩

theorem planeWord_injective (hη : η ≠ 0) (hJ : Function.Injective J.vecMulLinear) :
    Function.Injective (planeWord a η J) := by
  intro u v he
  apply hJ
  apply hyperplaneInput_injective η hη
  exact Subtype.ext (a.alpha_injective he)

def planeFirst (d : PD a η J) : P2 K →ₗ[K] M4 K :=
  ((conductorLift a.toCoefficients.gamma a.gamma_injective (PM a η J)).flip d).comp
    (planeWord a η J).rangeRestrict

theorem gamma_planeFirst (d : PD a η J) (u : P2 K) :
    a.toCoefficients.gamma (planeFirst a η J d u) = planeWord a η J u * d.val :=
  map_conductorLift _ a.gamma_injective _ _ _

theorem span_planeFirst :
    planePhysical a η J = Submodule.span K
      (Set.range (fun t : PD a η J × P2 K => planeFirst a η J t.1 t.2)) := by
  rw [planePhysical,conductorPhysicalSpace_eq_span _ a.gamma_injective]
  congr 1
  ext C
  constructor
  · rintro ⟨⟨⟨w,u,rfl⟩,d⟩,rfl⟩
    exact ⟨(d,u),rfl⟩
  · rintro ⟨⟨d,u⟩,rfl⟩
    exact ⟨((planeWord a η J).rangeRestrict u,d),rfl⟩

theorem planeReciprocity (hη : η ≠ 0) (d : PD a η J) (u v : P2 K) :
    (u ᵥ* J) ᵥ* planeFirst a η J d v = (v ᵥ* J) ᵥ* planeFirst a η J d u := by
  apply hyperplaneInput_injective η hη
  apply Subtype.ext
  rw [hyperplaneInput_val,hyperplaneInput_val,
    ← vecMulVec_mul η (u ᵥ* J),← vecMulVec_mul η (v ᵥ* J)]
  rw [a.rotate.rotate.exact_formula, a.rotate.rotate.exact_formula]
  apply Finset.sum_congr rfl
  intro i _
  change (a.toCoefficients.gamma (planeFirst a η J d v) i * planeWord a η J u i) • a.V i =
    (a.toCoefficients.gamma (planeFirst a η J d u) i * planeWord a η J v i) • a.V i
  rw [gamma_planeFirst,gamma_planeFirst,Pi.mul_apply,Pi.mul_apply]
  congr 1
  ring


abbrev PlaneTest (K : Type*) := Matrix (Fin 4) (Fin 2) K

def planeRestrict : (M4 K →ₗ[K] V K) →ₗ[K] PlaneTest K →ₗ[K] V K where
  toFun f := f.comp (mulRightLinearMap (Fin 4) K J)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

abbrev planeRestricted :=
  (a.toCoefficients.physicalContractionSpan η Set.univ).map (planeRestrict J)

theorem planeSep (C : M4 K) :
    separableMap matrixTracePairing η (J*C) ∈ planeRestricted a η J := by
  refine ⟨_,a.trace_separable_mem_physicalContractionSpan η C,?_⟩
  apply LinearMap.ext
  intro N
  ext q
  change separableMap matrixTracePairing η C (N*J) q =
    separableMap matrixTracePairing η (J*C) N q
  rw [separableMap_apply,separableMap_apply,matrixTracePairing_apply,
    matrixTracePairing_apply,Matrix.mul_assoc]

theorem all_planeSep (R : PlaneTest K) (hR : J * R = 1) (C : PlaneMatrix K) :
    separableMap matrixTracePairing η C ∈ planeRestricted a η J := by
  have h := planeSep a η J (R*C)
  rwa [← Matrix.mul_assoc,hR,Matrix.one_mul] at h

theorem planeWeight (hη : η ≠ 0) (d : PD a η J) (u v : P2 K)
    (x : V K) (θ z : V K) :
    ∑ i, (d.val i * a.toCoefficients.alpha (vecMulVec θ (u ᵥ* J)) i) *
      (z ⬝ᵥ a.toCoefficients.physicalContraction η i (vecMulVec x (v ᵥ* J))) =
      trace (vecMulVec x (v ᵥ* J) * planeFirst a η J d u) * (z ⬝ᵥ θ) := by
  calc
    _ = trace (vecMulVec x z * vecMulVec θ (u ᵥ* J) * planeFirst a η J d v) := by
      rw [trace_mul_comm (_ * _), ← Matrix.mul_assoc,a.trace_identity]
      apply Finset.sum_congr rfl
      intro i _
      have h := congrFun (gamma_planeFirst a η J d v) i
      change trace (a.W i * planeFirst a η J d v) = _ at h
      rw [Coefficients.physicalContraction_rankOne, h,Pi.mul_apply,planeWord_spec]
      simp only [Coefficients.alpha,Coefficients.beta,traceCoordinates,
        LinearMap.coe_mk,AddHom.coe_mk]
      ring
    _ = _ := by
      simp only [vecMulVec_mul, vecMul_vecMulVec,smul_vecMul,trace_vecMulVec,
        dotProduct_smul,smul_eq_mul]
      rw [planeReciprocity a η J hη d v u]
      exact mul_comm _ _

theorem planeWeight_full (hη : η ≠ 0) (d : PD a η J) (u : P2 K) (θ : V K) :
    ∑ i, (d.val i * a.toCoefficients.alpha (vecMulVec θ (u ᵥ* J)) i) •
       planeRestrict J (a.toCoefficients.physicalContraction η i) =
      separableMap matrixTracePairing θ (J * planeFirst a η J d u) := by
  classical
  apply Matrix.ext_linearMap
  intro i j
  apply LinearMap.ext_ring
  ext q
  change (∑ i, (d.val i * a.toCoefficients.alpha (vecMulVec θ (u ᵥ* J)) i) •
      planeRestrict J (a.toCoefficients.physicalContraction η i)) (Matrix.single i j 1) q =
    separableMap matrixTracePairing θ (J * planeFirst a η J d u) (Matrix.single i j 1) q
  have h := planeWeight a η J hη d u (Pi.single j 1) (Pi.single i 1) θ (Pi.single q 1)
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    planeRestrict,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.comp_apply,mulRightLinearMap_apply,
    separableMap_apply,matrixTracePairing_apply, ← Matrix.mul_assoc,
    Matrix.single_eq_single_vecMulVec_single,vecMulVec_mul]
  simpa only [single_dotProduct,one_mul,vecMulVec_mul] using h

theorem planeAll (hη : η ≠ 0) (C : PlaneMatrix K) (hc : C ∈ planeProjected a η J)
    (θ : V K) :
    separableMap matrixTracePairing θ C ∈ planeRestricted a η J := by
  obtain ⟨X,hX,rfl⟩ := hc
  change separableMap matrixTracePairing θ (J*X) ∈ planeRestricted a η J
  rw [span_planeFirst] at hX
  induction hX using Submodule.span_induction with
  | mem Y h =>
    obtain ⟨⟨d,u⟩,rfl⟩ := h
    rw [← planeWeight_full a η J hη d u θ]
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


def planeTests : (I → K) →ₗ[K] PlaneTest K →ₗ[K] V K :=
  Fintype.linearCombination K (fun i => planeRestrict J (a.toCoefficients.physicalContraction η i))

theorem planeTests_range : (planeTests a η J).range = planeRestricted a η J := by
  rw [planeTests,Fintype.range_linearCombination,planeRestricted,Coefficients.physicalContractionSpan,
    Submodule.map_span]
  congr 1
  ext f
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨⟨i,Set.mem_univ i⟩,rfl⟩,rfl⟩
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i.val,rfl⟩


end
end Square39
