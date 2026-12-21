module

public import Weighted39

@[expose] public section

/-! The preimage of the base has codimension at most three.
Decode it into matrices satisfying the exchange identity. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}


structure Exchange (H : Submodule K (V K)) (U : Submodule K (M4 K))
    (B : M4 K →ₗ[K] M4 K) : Prop where
  dim : finrank K H = 3
  size : 9 ≤ finrank K U
  sub : U ≤ columnsIn H
  kernel : finrank K ↥(U ⊓ B.ker : Submodule K (M4 K)) ≤ 1
  commute : ∀ C ∈ U, ∀ E ∈ U, B C * E = B E * C

namespace Decomposable
variable (A : Decomposable a η)

def source : Submodule K (M4 K) := columnsIn A.H ⊓ (B0 a η).comap A.weighted

def decoded : M4 K →ₗ[K] M4 K := a.toCoefficients.beta.leftInverse.comp A.weighted

theorem beta {C : M4 K} (h : C ∈ A.source) :
    a.toCoefficients.beta (A.decoded C) = A.weighted C := by
  obtain ⟨X,_,e⟩ := (show A.weighted C ∈ B0 a η from h.2)
  change a.toCoefficients.beta (a.toCoefficients.beta.leftInverse (A.weighted C)) = _
  rw [← e,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr a.beta_injective)]

theorem width : 9 ≤ finrank K A.source := by
  let F := (B0 a η).mkQ
  let L := (dualTest a η).ker
  have sub : B0 a η ≤ L := by
    rintro _ ⟨B,hB,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro x
    rw [from_beta,High39.Last.base_zero hB,dotProduct_zero,zero_smul]
    rfl
  have d := count_kernel F L
  have eq : F.ker = B0 a η := Submodule.ker_mkQ _
  rw [eq,inf_eq_right.mpr sub,b_dim _ _ A.prep.hη] at d
  have lim : finrank K L ≤ 15 := A.bound
  have small : finrank K (L.map F) ≤ 3 := by omega
  let T := F.comp A.weighted
  have low : finrank K ((columnsIn A.H).map T) ≤ 3 := by
    apply le_trans _ small
    apply Submodule.finrank_mono
    rintro _ ⟨C,hC,rfl⟩
    exact ⟨_,A.product ⟨C,hC,rfl⟩,rfl⟩
  have big := count_kernel T (columnsIn A.H)
  have e : T.ker = (B0 a η).comap A.weighted := by
    rw [show T = F.comp A.weighted from rfl,LinearMap.ker_comp,eq]
  rw [columns_dim,A.dim,e] at big
  unfold source
  omega

theorem exchange [Infinite K] : Exchange A.H A.source A.decoded := by
  refine ⟨A.dim,A.width,inf_le_left,?_,?_⟩
  · have sub : A.source ⊓ A.decoded.ker ≤ A.weighted.ker := by
      intro C hC
      apply LinearMap.mem_ker.mpr
      rw [← A.beta hC.1,LinearMap.mem_ker.mp hC.2,map_zero]
    exact (Submodule.finrank_mono sub).trans A.one
  intro C hC E hE
  rw [← gammaOut_mul a,← gammaOut_mul a,A.beta hC,A.beta hE]
  exact congrArg (gammaOut a) (mul_left_comm _ _ _)

end Decomposable
end
end Length39
#print axioms Length39.Decomposable.exchange
