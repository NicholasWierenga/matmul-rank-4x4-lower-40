module

public import ColumnPlane

@[expose] public section

/-! A fixed space of nine tests, acting on all full response
values. The compatibility equation is linear in the row. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {U : Set (V K)} {z : V K}

abbrev InputSpace (η : V K) := P3 K →ₗ[K] coordinateHyperplane η

namespace TripleRead
variable (T : TripleRead a η r S)
def matrixAt : V K →ₗ[K] InputSpace η →ₗ[K] M4 K where
  toFun v :=
    { toFun := fun B => rowLinearEquiv.symm
        ((coordinateHyperplane η).subtype.comp (B.comp (T.Q v)))
      map_add' := by intros;rw [LinearMap.add_comp,LinearMap.comp_add,map_add]
      map_smul' := by intros;rw [LinearMap.smul_comp,LinearMap.comp_smul,map_smul];rfl }
  map_add' := by
    intro v w
    apply LinearMap.ext
    intro B
    simp only [map_add,LinearMap.comp_add,LinearMap.add_apply]
    rfl
  map_smul' := by
    intro c v
    apply LinearMap.ext
    intro B
    simp only [map_smul,LinearMap.comp_smul,LinearMap.smul_apply,RingHom.id_apply]
    rfl

theorem matrix_row (v : V K) (B : InputSpace η) (x : V K) :
    x ᵥ* T.matrixAt v B = (B (T.Q v x)).val := by
  rw [← vecMulLinear_apply,← rowLinearEquiv_apply]
  change rowLinearEquiv (rowLinearEquiv.symm
    ((coordinateHyperplane η).subtype.comp (B.comp (T.Q v)))) x = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem into (v : V K) (B : InputSpace η) :
    T.matrixAt v B ∈ matricesInto (S:=Fin 4) (coordinateHyperplane η) := by
  apply (mem_matricesInto _ _).mpr
  rintro _ ⟨x,rfl⟩
  rw [vecMulLinear_apply,matrix_row]
  exact (B (T.Q v x)).property

theorem read_inj : Function.Injective (T.matrixAt r) := by
  intro B C e
  apply LinearMap.ext
  intro x
  have h := congrArg (fun M => T.σ x ᵥ* M) e
  change T.σ x ᵥ* T.matrixAt r B = T.σ x ᵥ* T.matrixAt r C at h
  rw [matrix_row,matrix_row,T.lift] at h
  exact Subtype.ext h

def compatibilityRow : V K →ₗ[K] InputSpace η →ₗ[K] (I → K) where
  toFun v :=
    (LinearMap.mulLeft K (words a η v)).comp (a.toCoefficients.beta.comp (T.matrixAt r)) -
      (LinearMap.mulLeft K (words a η r)).comp (a.toCoefficients.beta.comp (T.matrixAt v))
  map_add' := by
    intro v w
    apply LinearMap.ext
    intro B
    simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply,
      map_add,add_mul]
    abel
  map_smul' := by
    intro c v
    apply LinearMap.ext
    intro B
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply,
      map_smul,smul_mul_assoc,smul_sub,RingHom.id_apply]

theorem product (v : V K) (B : InputSpace η) :
    B ∈ (T.compatibilityRow v).ker ↔
      words a η v * a.toCoefficients.beta (T.matrixAt r B) =
      words a η r * a.toCoefficients.beta (T.matrixAt v B) :=
  sub_eq_zero

theorem detect (v : V K) (vn : v ≠ 0) (B : InputSpace η) (h : B ∈ (T.compatibilityRow v).ker)
    (hz : T.matrixAt v B = 0) : B = 0 := by
  have rel := (T.product v B).mp h
  rw [hz,map_zero,mul_zero] at rel
  have prep := T.root.win.prep
  have nw : words a η v ≠ 0 := fun e =>
    vn (words_injective _ _ prep.hη (e.trans (map_zero _).symm))
  have zero := (prep.hnz _ (words_mem _ _ v) _ ⟨_,T.into r B,rfl⟩ rel).resolve_left nw
  exact T.read_inj ((a.beta_injective (zero.trans (map_zero _).symm)).trans (map_zero _).symm)

end TripleRead
end
end Five39
