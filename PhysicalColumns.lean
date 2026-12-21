module

public import NoFive

@[expose] public section

/-! The concrete physical space is spanned by columns of the
matrix blocks. Every linear reading is obtained from the dual tests. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}

open High39.Tests
variable {X : Type*} [AddCommGroup X] [Module K X]
variable (a : Square K I) (η : V K) (N : Submodule K (I → K)) (U : X →ₗ[K] V K)

def column (z : I → K) (y : V K) : V K →ₗ[K] V K :=
  ((mulVecBilin K K).flip y).comp (block a η z)

def physical : Submodule K (X →ₗ[K] V K) :=
  Submodule.span K {F | ∃ z ∈ N, ∃ y, (column a η z y).comp U = F}

def restrictDual : Double K →ₗ[K] Space K X where
  toFun W := W.comp U
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

abbrev tests := (dualTest a η).range.map (restrictDual U)

theorem at_tests (u : X) (b : V K) :
    (tests a η U).map (atPair u b) = evaluatedDual a η (U u) b := by
  rw [tests,← Submodule.map_comp]
  rfl

def singleRead (p : V K) : (X →ₗ[K] V K) →ₗ[K] Space K X where
  toFun F := ((diagonal K).flip p).comp F
  map_add' := by intros;rw [LinearMap.comp_add]
  map_smul' := by intros;rw [LinearMap.comp_smul,RingHom.id_apply]

variable (source : ∀ z ∈ N, ∀ u, a.toCoefficients.beta (block a η z (U u)) = words a η (U u) * z)
include source

theorem read_pure (p : V K) :
    physical a η N U ≤ (tests a η U).comap (singleRead p) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z,hz,y,rfl⟩
  refine ⟨_,⟨z * a.toCoefficients.alpha (vecMulVec y p),rfl⟩,?_⟩
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro x
  change rowLinearEquiv (gammaOut a (words a η (U u) * (z * a.toCoefficients.alpha (vecMulVec y p)))) x =
    ((block a η z (U u) *ᵥ y) ⬝ᵥ x) • p
  rw [← mul_assoc,← source z hz u,mul_comm,gammaOut_mul,rowLinearEquiv_apply,
    vecMulLinear_apply,mul_vecMulVec,vecMul_vecMulVec,dotProduct_comm]

theorem include_all (hn : η ≠ 0) (E : Submodule K (X →ₗ[K] V K))
    (le : E ≤ physical a η N U) : both E U ≤ tests a η U := by
  apply sup_le
  · rintro _ ⟨g,rfl⟩
    have eq : pack E g = ∑ i, singleRead (Pi.single i 1) (g i).val := by
      apply LinearMap.ext
      intro u
      apply LinearMap.ext
      intro b
      funext j
      rw [LinearMap.sum_apply,LinearMap.sum_apply,Finset.sum_apply]
      change (g j).val u ⬝ᵥ b = ∑ i, (((g i).val u ⬝ᵥ b) • (Pi.single i 1 : V K)) j
      simp [Pi.single_apply]
    rw [eq]
    exact Submodule.sum_mem _ (fun i _ => read_pure a η N U source _ (le (g i).property))
  rintro _ ⟨s,rfl⟩
  exact ⟨_,diagonal_mem hn s,rfl⟩

end
end High39.Last
