module

public import TwoFactor
public import SightReduction

@[expose] public section

/-! Every nonzero column combination at a two-dimensional sight
plane is realized by a whole second matrix on a fixed nonzero row. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

open Rank38
variable (η : V K) (J : Chart K)

def isColumn (D : ColMap K) : Prop :=
  ∃ φ : Output a η J →ₗ[K] K,
    ∀ u s, φ (sight (family a η J) u s) = s ⬝ᵥ D u

theorem column_factor (R : Test K) (fr : Frame a η J R)
    (hz : 4 ≤ finrank K (Z3 a η J)) (shape : ∃ Y, sightPlane a η J Y)
    (D : ColMap K) (col : isColumn a η J D) (dn : D ≠ 0) :
    ∃ z : Z3 a η J, ∃ g : coordinateHyperplane η, g ≠ 0 ∧
      ∀ u, second a η J z u = vecMulVec (D u) g.val := by
  obtain ⟨φ,hφ⟩ := col
  obtain ⟨Y,dy,sub⟩ := shape
  have reg (z : Z3 a η J) (h : ∀ q ∈ Y, q z = 0) : z = 0 := by
    obtain ⟨u,un⟩ := exists_ne (0 : P3 K)
    have e : family a η J z u = 0 := by
      apply LinearMap.ext
      intro s
      exact h _ (sub u ⟨s,rfl⟩)
    exact (family_nz _ _ _ fr.hη (rows_inj _ _ fr.hR) fr.h1 fr.hnz z u e).resolve_right un
  have nz : ∃ q ∈ Y, φ q ≠ 0 := by
    by_contra! h
    apply dn
    apply LinearMap.ext
    intro u
    funext i
    have eq := (hφ u (Pi.single i 1)).symm.trans (h _ (sub u ⟨Pi.single i 1,rfl⟩))
    simpa using eq
  have dim : finrank K (coordinateHyperplane η) < finrank K (Z3 a η J) := by
    have h := hyper_dim η fr.hη
    omega
  obtain ⟨z,g,gn,all⟩ := two_factor Y dy dim φ reg nz
  refine ⟨z,g,gn,?_⟩
  intro u
  apply rowLinearEquiv.injective
  rw [rowLinearEquiv_apply,rowLinearEquiv_apply]
  apply LinearMap.ext
  intro s
  have h := all _ (sub u ⟨s,rfl⟩)
  rw [hφ] at h
  rw [vecMulLinear_apply,vecMulLinear_apply,vecMul_vecMulVec]
  exact congrArg Subtype.val h

theorem column_injective (R : Test K) (fr : Frame a η J R)
    (hz : 4 ≤ finrank K (Z3 a η J)) (shape : ∃ Y, sightPlane a η J Y)
    (D : ColMap K) (col : isColumn a η J D) (dn : D ≠ 0) :
    Function.Injective D := by
  obtain ⟨z,g,gn,all⟩ := column_factor a η J R fr hz shape D col dn
  have zn : z ≠ 0 := by
    intro e
    subst z
    apply dn
    apply LinearMap.ext
    intro u
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (show g.val ≠ 0 from fun he => gn (Subtype.ext he))
    funext j
    have h := all u
    have z0 : second a η J 0 u = 0 := by
      apply a.beta_injective
      rw [beta_second,Submodule.coe_zero,mul_zero,map_zero]
    rw [z0] at h
    have eq : (D u j) * g.val i = 0 := congrArg (fun X : M4 K => X j i) h.symm
    exact (mul_eq_zero.mp eq).resolve_right hi
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  have zero : family a η J z u = 0 := by
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    change s ᵥ* second a η J z u = 0
    rw [all,hu,zero_vecMulVec,vecMul_zero]
  exact (family_nz _ _ _ fr.hη (rows_inj _ _ fr.hR) fr.h1 fr.hnz z u zero).resolve_left zn

end
end Square39

#print axioms Square39.column_injective
#print axioms Square39.column_factor
#print axioms Square39.sight_reduction
#print axioms Square39.at_least_four
