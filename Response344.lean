module

public import Growth344

@[expose] public section

/-! Column readings of the second conductor. -/
namespace Rect33
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Rect K I) (η : V K)

def realize (z : Z a η) : Three K →ₗ[K] M4 K :=
  a.toCoefficients.beta.leftInverse.comp ((LinearMap.mulRight K z.val).comp (rectWord a η))

theorem beta_realize (z : Z a η) (u : Three K) :
    a.toCoefficients.beta (realize a η z u) = rectWord a η u * z.val := by
  have mem : rectWord a η u * z.val ∈ rectB a η :=
    mem_conductor.mp z.property _ ⟨_,(hyperplaneInput η u).property,rfl⟩
  obtain ⟨B,_,hb⟩ := mem
  change a.toCoefficients.beta (a.toCoefficients.beta.leftInverse (rectWord a η u * z.val)) = _
  rw [← hb,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr a.beta_injective)]

def response : Three K →ₗ[K] V K →ₗ[K] Z a η →ₗ[K] V K where
  toFun u := (LinearMap.flip
    { toFun := fun z => (realize a η z u).vecMulLinear
      map_add' := by
        intro z w
        have eq : realize a η (z+w) u = realize a η z u + realize a η w u := by
          apply a.beta_injective
          rw [map_add,beta_realize,beta_realize,beta_realize,Submodule.coe_add,mul_add]
        apply LinearMap.ext
        intro x
        rw [eq]
        change x ᵥ* (realize a η z u + realize a η w u) = _
        rw [vecMul_add]
        rfl
      map_smul' := by
        intro c z
        have eq : realize a η (c • z) u = c • realize a η z u := by
          apply a.beta_injective
          rw [map_smul,beta_realize,beta_realize,Submodule.coe_smul,mul_smul_comm]
        apply LinearMap.ext
        intro x
        rw [eq]
        change x ᵥ* (c • realize a η z u) = _
        rw [vecMul_smul]
        rfl })
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro z
    change x ᵥ* realize a η z (u+v) = x ᵥ* realize a η z u + x ᵥ* realize a η z v
    rw [map_add,vecMul_add]
  map_smul' := by
    intro c u
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro z
    change x ᵥ* realize a η z (c • u) = c • (x ᵥ* realize a η z u)
    rw [map_smul,vecMul_smul]

abbrev FullOutput := Z a η →ₗ[K] V K


theorem response_val (u : Three K) (x : V K) (z : Z a η) :
    response a η u x z = (a.secondConductorIntoFamily η z u x).val := by
  have eq : realize a η z u =
      (a.secondConductorMatrix (coordinateHyperplane η) z (hyperplaneInput η u)).val := by
    apply a.beta_injective
    rw [beta_realize,a.beta_secondConductorMatrix]
    rfl
  change x ᵥ* realize a η z u = _
  rw [eq]
  simp only [ExactAlgorithm.coe_secondConductorIntoFamily,ExactAlgorithm.hyperplaneSecondConductorFamily,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,ExactAlgorithm.secondConductorLinearFamily_apply,
    Matrix.vecMulLinear_apply]

theorem response_kernel (u : Three K) :
    (response a η u).ker = blocked (a.secondConductorIntoFamily η) u := by
  ext x
  rw [LinearMap.mem_ker,mem_blocked]
  constructor
  · intro h z
    exact Subtype.ext ((response_val a η u x z).symm.trans (DFunLike.congr_fun h z))
  intro h
  apply LinearMap.ext
  intro z
  rw [response_val,h]
  rfl

end
end Rect33

#print axioms Rect33.response_kernel
