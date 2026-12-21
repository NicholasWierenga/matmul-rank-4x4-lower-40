module

public import HankelRead
public import Moments

@[expose] public section

/-! The rank-one moment curve in pencil coordinates. -/
namespace Square39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K : Type*} [Field K]

namespace Blocks
variable {d e : RowMap K} (B : Blocks d e)

def p (t : K) := B.P (moments 3 t)
def c (t : K) := B.C (moments 4 t)

theorem cn (t : K) : B.c t ≠ 0 := by
  intro h
  have e := B.C.injective (h.trans (map_zero B.C).symm)
  simpa [moments] using congrFun e 0

theorem many [Infinite K] (u : P3 K) (un : u ≠ 0) :
    {t : K | u ⬝ᵥ B.p t ≠ 0}.Infinite := by
  let L := (dotProductBilin K K u).comp B.P.toLinearMap
  apply moments_good L
  intro h
  apply un
  funext i
  have e : u ⬝ᵥ B.P (B.P.symm (Pi.single i 1)) = 0 :=
    DFunLike.congr_fun h (B.P.symm (Pi.single i 1))
  simpa using e

theorem curve (X : Chart K) (h : regular (d:=d) (e:=e) X) (t : K)
    (hs : B.samples X = moments 6 t) :
    X = vecMulVec (B.p t) (B.c t) := by
  apply B.test_ext
  intro i
  rw [vecMul_vecMulVec,test_read,p,LinearEquiv.symm_apply_apply,c]
  apply B.C.symm.injective
  rw [map_smul,LinearEquiv.symm_apply_apply]
  funext j
  change B.data X i j = (moments 3 t i) * (moments 4 t j)
  rw [B.reads X h,hs]
  exact pow_add t i.val j.val

include B in
theorem joint (x : V K) (hd : d x = 0) (he : e x = 0) : x = 0 := by
  obtain ⟨r,rfl⟩ := B.C.surjective x
  rw [B.left] at hd
  rw [B.right] at he
  have a := B.P.injective (hd.trans (map_zero B.P).symm)
  have b := B.P.injective (he.trans (map_zero B.P).symm)
  suffices r = 0 by rw [this,map_zero]
  funext i
  fin_cases i
  · exact congrFun b 0
  · exact congrFun a 0
  · exact congrFun a 1
  · exact congrFun a 2

theorem same_line (t : K) (x : V K) (hd : ∃ y : K, d x = y • B.p t)
    (he : ∃ y : K, e x = y • B.p t) : ∃ y : K, x = y • B.c t := by
  obtain ⟨r,rfl⟩ := B.C.surjective x
  obtain ⟨i,hi⟩ := hd
  obtain ⟨j,hj⟩ := he
  rw [B.left,p,← map_smul] at hi
  rw [B.right,p,← map_smul] at hj
  have a := B.P.injective hi
  have b := B.P.injective hj
  have f : r 1 = i := by simpa [moments] using congrFun a 0
  have g : r 1 = j*t := by simpa [moments] using congrFun b 1
  refine ⟨j,?_⟩
  rw [c,← map_smul]
  apply congrArg B.C
  funext l
  fin_cases l
  · exact congrFun b 0
  · exact congrFun b 1
  · exact congrFun b 2
  · have z : r 3 = i*t^2 := congrFun a 2
    change r 3 = j*t^3
    rw [z,← f,g]
    ring

end Blocks
end
end Square39
