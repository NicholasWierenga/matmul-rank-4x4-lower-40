module

public import HankelCurve

@[expose] public section

/-! A linear row on the six samples which stays proportional to
the cubic moment curve has a quadratic proportionality factor. -/
namespace Square39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K : Type*} [Field K]

namespace Blocks
variable {d e : RowMap K} (B : Blocks d e)

theorem proportional (S : Set K) (inf : S.Infinite)
    (g : Six K →ₗ[K] V K)
    (h : ∀ t ∈ S, ∃ r : K, g (moments 6 t) = r • B.c t) :
    ∃ u : P3 K, ∀ t ∈ S,
      g (moments 6 t) = (u ⬝ᵥ B.p t) • B.c t := by
  let r := B.C.symm.toLinearMap.comp g
  let L := (LinearMap.proj (0 : Fin 4)).comp r
  let M := (LinearMap.proj (3 : Fin 4)).comp r
  have id (t : K) (a : K) (ha : g (moments 6 t) = a • B.c t) :
      L (moments 6 t) = a ∧ M (moments 6 t) = a * t^3 := by
    change B.C.symm (g (moments 6 t)) 0 = a ∧ B.C.symm (g (moments 6 t)) 3 = a * t^3
    rw [ha,c,map_smul,LinearEquiv.symm_apply_apply]
    simp [moments]
  obtain ⟨a,ha⟩ := moments_truncate S inf L M (by
    intro t ht
    obtain ⟨s,hs⟩ := h t ht
    rw [(id t s hs).1,(id t s hs).2])
  let L' := (dotProductBilin K K a).comp B.P.symm.toLinearMap
  let u := (dotProductEquiv K (Fin 3)).symm L'
  have test (p : P3 K) : u ⬝ᵥ p = a ⬝ᵥ B.P.symm p :=
    DFunLike.congr_fun ((dotProductEquiv K (Fin 3)).apply_symm_apply L') p
  refine ⟨u,?_⟩
  intro t ht
  obtain ⟨s,hs⟩ := h t ht
  rw [hs,test,p,LinearEquiv.symm_apply_apply,← ha,(id t s hs).1]

theorem vanish (S : Set K) (inf : S.Infinite) (g : Six K →ₗ[K] V K)
    (h : ∀ t ∈ S, g (moments 6 t) = 0) (v : Six K) : g v = 0 := by
  funext i
  have eq := moments_span S inf ((LinearMap.proj i).comp g) (fun t ht => congrFun (h t ht) i)
  exact DFunLike.congr_fun eq v

end Blocks
end
end Square39
