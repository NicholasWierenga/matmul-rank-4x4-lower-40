module

public import CleanCenter

@[expose] public section

/-! The second matrix for a word in any projected conductor,
expressed without rescaling. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)


def block : (I → K) →ₗ[K] V K →ₗ[K] M4 K where
  toFun w := a.toCoefficients.beta.leftInverse.comp ((LinearMap.mulRight K w).comp (words a η))
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro u
    change a.toCoefficients.beta.leftInverse (words a η u * (x+y)) =
      a.toCoefficients.beta.leftInverse (words a η u * x) +
      a.toCoefficients.beta.leftInverse (words a η u * y)
    rw [mul_add,map_add]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro u
    change a.toCoefficients.beta.leftInverse (words a η u * (c • x)) =
      c • a.toCoefficients.beta.leftInverse (words a η u * x)
    rw [mul_smul_comm,map_smul]

theorem block_beta {f : V K} {w : I → K} (hw : w ∈ atZ a η f)
    {u : V K} (hu : f ⬝ᵥ u = 0) :
    a.toCoefficients.beta (block a η w u) = words a η u * w := by
  obtain ⟨B,_,hb⟩ := (atZ_iff _ _ _ _).mp hw u hu
  change a.toCoefficients.beta (a.toCoefficients.beta.leftInverse (words a η u * w)) = _
  rw [← hb,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr a.beta_injective)]

theorem block_mem {f : V K} {w : I → K} (hw : w ∈ atZ a η f)
    {u : V K} (hu : f ⬝ᵥ u = 0) :
    block a η w u ∈ matricesInto (S := Fin 4) (coordinateHyperplane η) := by
  obtain ⟨B,hB,hb⟩ := (atZ_iff _ _ _ _).mp hw u hu
  rwa [← a.beta_injective (hb.trans (block_beta _ _ hw hu).symm)]

variable (f : V K) (c : I → Kˣ) (J : Chart K) (R : Test K)

def changeWords (fn : f ≠ 0) (rd : Ready (a.rescale c) η J R f) :
    atZ a η f →ₗ[K] Z3 (a.rescale c) η J :=
  ((coordinateScale c).toLinearMap.domRestrict (atZ a η f)).codRestrict _ (by
    intro w
    rw [← atZ_chart _ _ _ fn J R rd.core.hR rd.hf]
    exact (mem_rescaled _ _ c f w.val).mpr w.property)

theorem block_chart (fn : f ≠ 0) (rd : Ready (a.rescale c) η J R f)
    (w : atZ a η f) (u : P3 K) :
    second (a.rescale c) η J (changeWords a η f c J R fn rd w) u =
      block a η w.val (u ᵥ* J) := by
  apply a.beta_injective
  have orth : f ⬝ᵥ (u ᵥ* J) = 0 := by
    rw [dotProduct_comm,← dotProduct_mulVec,rd.hf,dotProduct_zero]
  rw [block_beta _ _ w.property orth]
  have exp := beta_second (a.rescale c) η J (changeWords _ _ _ _ _ _ fn rd w) u
  exact exp.trans (rescale_product a η c (u ᵥ* J) w.val)

theorem word_relation (fn : f ≠ 0) (rd : Ready (a.rescale c) η J R f)
    (w : atZ a η f) (u : P3 K) (s : V K) :
    (sight (family (a.rescale c) η J) u s (changeWords a η f c J R fn rd w)).val =
      s ᵥ* block a η w.val (u ᵥ* J) := by
  change s ᵥ* second (a.rescale c) η J (changeWords a η f c J R fn rd w) u = _
  rw [block_chart]

end
end Moving39
