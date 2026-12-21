module

public import FullFive39

@[expose] public section

/-! Transport physical data through the two coefficient normalizations. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (f : V K) (c : I → Kˣ)

theorem unscale_rotated (fn : f ≠ 0) (z : fullZ (a.rescale c).rotate.rotate f) :
    ∃ z' : fullZ a.rotate.rotate f,
      ∀ s, realize a.rotate.rotate f z' s = realize (a.rescale c).rotate.rotate f z s := by
  let x := coordinateScale c (coordinateScale c z.val)
  have val (s : V K) :
      a.toCoefficients.alpha (realize (a.rescale c).rotate.rotate f z s) =
        words a.rotate.rotate f s * x := by
    have e := beta_realize (a.rescale c).rotate.rotate f z s
    change (a.toCoefficients.rescale c).alpha _ =
      (a.toCoefficients.rescale c).gamma (vecMulVec f s) * z.val at e
    rw [Coefficients.alpha_rescale,Coefficients.gamma_rescale,LinearMap.comp_apply,
      LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.coe_coe,LinearEquiv.symm_apply_eq] at e
    rw [e]
    funext i
    change (c i).val * ((c i).val * words a.rotate.rotate f s i * z.val i) =
      words a.rotate.rotate f s i * ((c i).val * ((c i).val * z.val i))
    ring
  have mem : x ∈ fullZ a.rotate.rotate f := by
    apply (fullZ_iff _ _ fn _).mpr
    intro s
    exact ⟨_,realize_mem (a.rescale c).rotate.rotate f z s,val s⟩
  refine ⟨⟨x,mem⟩,fun s => a.rotate.rotate.beta_injective ?_⟩
  rw [beta_realize]
  exact (val s).symm

theorem response_scale (fn : f ≠ 0) :
    finrank K (planeValues a f) ≤ finrank K (planeValues (a.rescale c) f) := by
  let E : fullZ a f →ₗ[K] fullZ (a.rescale c) f :=
    ((coordinateScale c).toLinearMap.domRestrict _).codRestrict _ (by
      intro z
      apply (fullZ_iff _ _ fn _).mpr
      intro s
      change words (a.rescale c) f s * coordinateScale c z.val ∈ B0 a f
      rw [rescale_product]
      exact (fullZ_iff _ _ fn _).mp z.property s)
  have act (z : fullZ a f) (s : V K) :
      realize (a.rescale c) f (E z) s = realize a f z s := by
    apply a.beta_injective
    exact (beta_realize (a.rescale c) f (E z) s).trans
      ((rescale_product a f c s z.val).trans (beta_realize a f z s).symm)
  let P : FullOutput (a.rescale c) f →ₗ[K] FullOutput a f :=
    { toFun := fun t => t.comp E
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have sub : planeValues a f ≤ (planeValues (a.rescale c) f).map P := by
    apply iSup_le
    intro s
    rintro _ ⟨x,rfl⟩
    refine ⟨response (a.rescale c) f s x,(normalizedRead (a.rescale c) f s x).property,?_⟩
    apply LinearMap.ext
    intro z
    change x ᵥ* realize (a.rescale c) f (E z) s = x ᵥ* realize a f z s
    rw [act]
  exact (Submodule.finrank_mono sub).trans (Submodule.finrank_map_le _ _)

end
end Length39.Three
