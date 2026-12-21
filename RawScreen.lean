module

public import OpenKernel
public import Captures

@[expose] public section

/-! A test for injectivity of evaluation on the joint symmetrizer,
linear in the moving center and without a choice of basis on the
moving hyperplane. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

abbrev AlternatingTarget (K : Type*) [Field K] := V K →ₗ[K] V K →ₗ[K] V K
abbrev NullRows (r t : V K) :=
  (LinearMap.applyₗ (R:=K) (M₂:=V K) r).ker ⊓ (LinearMap.applyₗ (R:=K) (M₂:=V K) t).ker

variable {t : V K}
def anti (a : Square K I) (η t f : V K) (X : End K (V K)) (z : I → K) :
    AlternatingTarget K :=
  let A := ((vecMulBilin K K).comp X).flip.comp ((block a η z).comp (rowProject t f))
  A.flip - A

theorem anti_apply (X : End K (V K)) (z : I → K) (p q : V K) :
    anti a η t f X z p q =
      X p ᵥ* block a η z (rowProject t f q) - X q ᵥ* block a η z (rowProject t f p) := rfl

def screen (a : Square K I) (η r t : V K) :
    V K →ₗ[K] NullRows r t →ₗ[K] (I → K) →ₗ[K] AlternatingTarget K where
  toFun f :=
    { toFun := fun X =>
        { toFun := anti a η t f X.val
          map_add' := by
            intro x y
            apply LinearMap.ext
            intro p
            apply LinearMap.ext
            intro q
            simp only [LinearMap.add_apply,anti_apply,map_add,vecMul_add]
            abel
          map_smul' := by
            intro c x
            apply LinearMap.ext
            intro p
            apply LinearMap.ext
            intro q
            simp only [LinearMap.smul_apply,anti_apply,map_smul,vecMul_smul,smul_sub,RingHom.id_apply] }
      map_add' := by
        intro X Y
        apply LinearMap.ext
        intro z
        apply LinearMap.ext
        intro p
        apply LinearMap.ext
        intro q
        change anti a η t f (X.val+Y.val) z p q = anti a η t f X.val z p q + anti a η t f Y.val z p q
        simp only [anti_apply,LinearMap.add_apply,add_vecMul]
        abel
      map_smul' := by
        intro c X
        apply LinearMap.ext
        intro z
        apply LinearMap.ext
        intro p
        apply LinearMap.ext
        intro q
        change anti a η t f (c • X.val) z p q = c • anti a η t f X.val z p q
        simp only [anti_apply,LinearMap.smul_apply,smul_vecMul,smul_sub] }
  map_add' := by
    intro f g
    apply LinearMap.ext
    intro X
    apply LinearMap.ext
    intro z
    apply LinearMap.ext
    intro p
    apply LinearMap.ext
    intro q
    change anti a η t (f+g) X.val z p q = anti a η t f X.val z p q + anti a η t g X.val z p q
    simp only [anti_apply,map_add,LinearMap.add_apply,vecMul_add]
    abel
  map_smul' := by
    intro c f
    apply LinearMap.ext
    intro X
    apply LinearMap.ext
    intro z
    apply LinearMap.ext
    intro p
    apply LinearMap.ext
    intro q
    change anti a η t (c • f) X.val z p q = c • anti a η t f X.val z p q
    simp only [anti_apply,map_smul,LinearMap.smul_apply,vecMul_smul,smul_sub]

end
end Five39
