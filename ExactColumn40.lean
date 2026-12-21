module

public import AdjustedGap40

@[expose] public section

/-! At an exact chart, agreement on the three incident arguments is already agreement on all four. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.DoubleColumn Length39.Projected High39.Tests
variable {θ : V K} {y : I → K}

structure ExactChart (a : Square K I) (η f : V K) : Prop where
  scene : Scene a η
  dim : finrank K (atZ a η f) = 4
  full : finrank K (fullZ a η) = 3
  three : 3 ≤ finrank K (standard a η f)
  upper : finrank K (projectedMaps a η f) ≤ 4
  eq : (chartTest a η f).ker = (dualTest a η).ker

def Redundant (a : Square K I) (η f : V K) (y : I → K) :=
  (standard a η f).comap ((restrict f).comp (High39.Last.columns a η y))

namespace ExactChart
variable (A : ExactChart a η f)
include A

theorem active : ∃ y ∈ atZ a η f, y ∉ fullZ a η := by
  by_contra! no
  have d := Submodule.finrank_mono (show atZ a η f ≤ fullZ a η from no)
  rw [A.dim,A.full] at d
  contradiction

theorem lifted (hy : y ∈ atZ a η f) (u : V K) :
    words a η u * y ∈ (dualTest a η).ker := by
  rw [← A.eq]
  rw [← global_fibre] at hy
  exact killed (fun v hv => kill A.scene.prep hy u v hv)

theorem extend {z w : I → K}
    (on : ∀ u : V K, f ⬝ᵥ u = 0 → gammaOut a (words a η u * z) = gammaOut a (words a η u * w))
    (u : V K) : gammaOut a (words a η u * z) = gammaOut a (words a η u * w) := by
  have e : z-w ∈ (chartTest a η f).ker := by
    apply killed
    intro v hv
    change gammaOut a (words a η v * (z-w)) = 0
    rw [mul_sub,map_sub,on v hv,sub_self]
  rw [A.eq] at e
  have h := DFunLike.congr_fun (LinearMap.mem_ker.mp e) u
  have eq : rowLinearEquiv (gammaOut a (words a η u * (z-w))) = 0 := h
  rw [mul_sub,map_sub] at eq
  exact sub_eq_zero.mp (rowLinearEquiv.injective (eq.trans rowLinearEquiv.map_zero.symm))

theorem full_columns (hy : y ∈ atZ a η f) (ht : θ ∈ Redundant a η f y) :
    ∃ F ∈ fullMaps a η, ∀ u v,
      gammaOut a (words a η u * (words a θ v * y)) = vecMulVec (F u) v := by
  obtain ⟨F,hF,e⟩ := ht
  refine ⟨F,hF,?_⟩
  intro u v
  obtain ⟨z,hz⟩ := full_read a η F hF v
  rw [← hz]
  apply A.extend
  intro w hw
  have h : F w = block a η y w *ᵥ θ := DFunLike.congr_fun e ⟨w,hw⟩
  rw [hz,h,mul_left_comm,← block_beta a η hy hw]
  change gammaOut a (a.toCoefficients.alpha (vecMulVec θ v) *
    a.toCoefficients.beta (block a η y w)) = _
  rw [gammaOut_mul,mul_vecMulVec]

theorem axis (G : Gap a η) (hy : y ∈ atZ a η f) (out : y ∉ fullZ a η)
    (ht : θ ∈ Redundant a η f y) : θ ∈ axes G := by
  obtain ⟨u,miss⟩ : ∃ u, words a η u * y ∉ B0 a η :=
    not_forall.mp (mt (fullZ_iff _ _ A.scene.prep.hη _).mpr out)
  let z := words a η u * y
  obtain ⟨B,_,e⟩ := G.remove z (A.lifted hy u)
  have nz : G.σ z ≠ 0 := by
    intro h
    have m := G.remove z (A.lifted hy u)
    rw [h,zero_smul,sub_zero] at m
    exact miss m
  obtain ⟨F,_,hF⟩ := A.full_columns hy ht
  apply LinearMap.mem_ker.mpr
  apply G.recovered (w:=(G.σ z)⁻¹ • (F u - B *ᵥ θ))
  intro v
  have e' : gammaOut a (words a θ v * (z - G.σ z • G.q)) = vecMulVec (B *ᵥ θ) v := by
    rw [← e]
    change gammaOut a (a.toCoefficients.alpha (vecMulVec θ v) * a.toCoefficients.beta B) = _
    rw [gammaOut_mul,mul_vecMulVec]
  rw [mul_sub,map_sub,mul_smul_comm,map_smul] at e'
  have p : gammaOut a (words a θ v * z) = vecMulVec (F u) v := by
    unfold z
    rw [mul_left_comm,hF]
  rw [p] at e'
  have h : vecMulVec (F u) v - vecMulVec (B *ᵥ θ) v = G.σ z • gammaOut a (words a θ v * G.q) := by
    rw [← e'];abel
  change gammaOut a (words a θ v * G.q) = _
  rw [smul_vecMulVec,sub_vecMulVec,h,
    inv_smul_smul₀ nz]

end ExactChart

end
end Length39.Four
