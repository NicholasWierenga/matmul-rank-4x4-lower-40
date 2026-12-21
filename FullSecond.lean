module

public import Window

@[expose] public section

/-! Matrix realizations of the unprojected second conductor,
and comparison to any normalized chart. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)


def realize (z : fullZ a η) : V K →ₗ[K] M4 K :=
  a.toCoefficients.beta.leftInverse.comp ((LinearMap.mulRight K z.val).comp (words a η))

theorem beta_realize (z : fullZ a η) (u : V K) :
    a.toCoefficients.beta (realize a η z u) = words a η u * z.val := by
  have mem : words a η u * z.val ∈ B0 a η := mem_conductor.mp z.property _ (words_mem _ _ _)
  obtain ⟨B,_,hb⟩ := mem
  change a.toCoefficients.beta (a.toCoefficients.beta.leftInverse (words a η u * z.val)) = _
  rw [← hb,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr a.beta_injective)]

theorem realize_mem (z : fullZ a η) (u : V K) :
    realize a η z u ∈ matricesInto (S := Fin 4) (coordinateHyperplane η) := by
  have mem : words a η u * z.val ∈ B0 a η := mem_conductor.mp z.property _ (words_mem _ _ _)
  obtain ⟨B,hB,hb⟩ := mem
  rwa [← a.beta_injective (hb.trans (beta_realize _ _ z u).symm)]

def response : V K →ₗ[K] V K →ₗ[K] fullZ a η →ₗ[K] V K where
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

abbrev FullOutput := fullZ a η →ₗ[K] V K

def fullColumn (D : End K (V K)) : Prop :=
  ∃ φ : FullOutput a η →ₗ[K] K, ∀ u s, φ (response a η u s) = s ⬝ᵥ D u

variable (c : I → Kˣ) (J : Chart K)

def embed : fullZ a η →ₗ[K] Z3 (a.rescale c) η J :=
  ((coordinateScale c).toLinearMap.domRestrict (fullZ a η)).codRestrict _ (by
    intro z
    apply mem_conductor.mpr
    rintro _ ⟨u,rfl⟩
    change words (a.rescale c) η (u ᵥ* J) * coordinateScale c z.val ∈ B0 a η
    rw [rescale_product]
    exact mem_conductor.mp z.property _ (words_mem a η _))

theorem compare_realize (z : fullZ a η) (u : P3 K) :
    second (a.rescale c) η J (embed a η c J z) u = realize a η z (u ᵥ* J) := by
  apply a.beta_injective
  rw [beta_realize]
  have exp := beta_second (a.rescale c) η J (embed a η c J z) u
  exact exp.trans (rescale_product a η c (u ᵥ* J) z.val)

def restrictColumn (D : End K (V K)) : ColMap K := D.comp J.vecMulLinear

theorem restrict_mem (D : End K (V K)) (h : fullColumn a η D) :
    isColumn (a.rescale c) η J (restrictColumn J D) := by
  obtain ⟨φ,hφ⟩ := h
  let R : Output (a.rescale c) η J →ₗ[K] FullOutput a η :=
    { toFun := fun T => (coordinateHyperplane η).subtype.comp (T.comp (embed a η c J))
      map_add' := by intros;rw [LinearMap.add_comp,LinearMap.comp_add]
      map_smul' := by intros;rw [LinearMap.smul_comp,LinearMap.comp_smul,RingHom.id_apply] }
  refine ⟨φ.comp R,?_⟩
  intro u s
  have e : R (sight (family (a.rescale c) η J) u s) = response a η (u ᵥ* J) s := by
    apply LinearMap.ext
    intro z
    change s ᵥ* second (a.rescale c) η J (embed a η c J z) u =
      s ᵥ* realize a η z (u ᵥ* J)
    rw [compare_realize]
  rw [LinearMap.comp_apply,e,hφ]
  rfl

end
end Moving39
