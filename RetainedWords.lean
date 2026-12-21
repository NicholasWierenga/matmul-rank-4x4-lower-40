module

public import DualTwentySeven

@[expose] public section

/-! Contracting full tables with a second column leaves at least
z* - t* words. At dual rank 27 the kernel of the dual map is
exactly the twelve-dimensional second code. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
variable {θ : V K}


def contract (a : Square K I) (η θ : V K) : fullZ a η →ₗ[K] Dual K (planeValues a η) :=
  (((dotProductBilin K K θ).domRestrict (coordinateHyperplane η)).compRight K).comp (fullTable a η)

abbrev retained (a : Square K I) (η θ : V K) :=
  (contract a η θ).ker.map (fullZ a η).subtype

theorem retained_dim (a : Square K I) (η θ : V K) :
    finrank K (fullZ a η) ≤ finrank K (planeValues a η) + finrank K (retained a η θ) := by
  let _ : AddCommGroup (planeValues a η) := Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  have hi := (contract a η θ).range.finrank_le
  rw [Subspace.dual_finrank_eq] at hi
  rw [retained,Submodule.finrank_map_subtype_eq]
  exact (contract a η θ).finrank_range_add_finrank_ker.ge.trans (Nat.add_le_add_right hi _)

theorem retained_zero {z : fullZ a η} (hz : z ∈ (contract a η θ).ker) (u : V K) :
    realize a η z u *ᵥ θ = 0 := by
  funext i
  have h := DFunLike.congr_fun (LinearMap.mem_ker.mp hz)
    (normalizedRead a η u (Pi.single i 1))
  change θ ⬝ᵥ (fullTable a η z (normalizedRead a η u (Pi.single i 1))).val = 0 at h
  rwa [table_read,dotProduct_comm,← dotProduct_mulVec,single_dotProduct,one_mul] at h

theorem full_kernel (hn : η ≠ 0) (hr : Fintype.card I = 39)
    (big : finrank K (dualTest a η).range = 27) :
    (dualTest a η).ker = B0 a η := by
  have sub : B0 a η ≤ (dualTest a η).ker := by
    rintro _ ⟨B,hB,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro x
    rw [from_beta,High39.Last.base_zero hB,dotProduct_zero,zero_smul]
    rfl
  have d := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=I → K) (V₂:=Double K) (dualTest a η)
  rw [Module.finrank_fintype_fun_eq_card,hr,big] at d
  exact (Submodule.eq_of_le_of_finrank_le sub (by rw [b_dim _ _ hn];omega)).symm

theorem mixed (hn : η ≠ 0) (hr : Fintype.card I = 39)
    (big : finrank K (dualTest a η).range = 27) {z : fullZ a η}
    (hz : z ∈ (contract a η θ).ker) (v : V K) : words a θ v * z.val ∈ B0 a η := by
  rw [← full_kernel hn hr big]
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro x
  change rowLinearEquiv (gammaOut a (words a η u * (words a θ v * z.val))) x = 0
  rw [mul_left_comm,← beta_realize]
  change rowLinearEquiv (gammaOut a
    (a.toCoefficients.alpha (vecMulVec θ v) * a.toCoefficients.beta (realize a η z u))) x = 0
  rw [gammaOut_mul,mul_vecMulVec,retained_zero hz u,zero_vecMulVec,map_zero,LinearMap.zero_apply]

end
end Length39
