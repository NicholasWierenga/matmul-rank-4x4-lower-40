module

public import Blocks

@[expose] public section

/-! In pencil coordinates the two symmetry equations are the two
overlapping symmetric three-by-three blocks of a Hankel matrix. -/
namespace Square39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K : Type*} [Field K]

namespace Blocks
variable {d e : RowMap K} (B : Blocks d e)

def test (i : Fin 3) : P3 K :=
  (dotProductEquiv K (Fin 3)).symm ((LinearMap.proj i).comp B.P.symm.toLinearMap)

theorem test_read (i : Fin 3) (v : P3 K) : B.test i ⬝ᵥ v = B.P.symm v i :=
  DFunLike.congr_fun ((dotProductEquiv K (Fin 3)).apply_symm_apply
    ((LinearMap.proj i).comp B.P.symm.toLinearMap)) v

theorem test_ext (X Y : Chart K) (h : ∀ i, B.test i ᵥ* X = B.test i ᵥ* Y) : X = Y := by
  have eq (x : V K) : X *ᵥ x = Y *ᵥ x := by
    apply B.P.symm.injective
    funext i
    rw [← test_read,← test_read,dotProduct_mulVec,dotProduct_mulVec,h]
  ext i j
  simpa using congrFun (eq (Pi.single j 1)) i

def data (X : Chart K) (i : Fin 3) := B.C.symm (B.test i ᵥ* X)

def regular (X : Chart K) : Prop :=
  (∀ u v, d (u ᵥ* X) ⬝ᵥ v = d (v ᵥ* X) ⬝ᵥ u) ∧
  (∀ u v, e (u ᵥ* X) ⬝ᵥ v = e (v ᵥ* X) ⬝ᵥ u)

theorem shift (X : Chart K) (h : regular (d:=d) (e:=e) X) (i j : Fin 3) :
    B.data X i j.succ = B.data X j i.succ ∧
    B.data X i (Fin.castSucc j) = B.data X j (Fin.castSucc i) := by
  have left (a b : Fin 3) : d (B.test a ᵥ* X) ⬝ᵥ B.test b = B.data X a b.succ := by
    rw [dotProduct_comm,test_read]
    have f := B.left (B.data X a)
    rw [show B.C (B.data X a) = B.test a ᵥ* X from B.C.apply_symm_apply _] at f
    rw [f,LinearEquiv.symm_apply_apply]
    fin_cases b <;> rfl
  have right (a b : Fin 3) : e (B.test a ᵥ* X) ⬝ᵥ B.test b = B.data X a b.castSucc := by
    rw [dotProduct_comm,test_read]
    have f := B.right (B.data X a)
    rw [show B.C (B.data X a) = B.test a ᵥ* X from B.C.apply_symm_apply _] at f
    rw [f,LinearEquiv.symm_apply_apply]
    fin_cases b <;> rfl
  rw [← left,← left,← right,← right]
  exact ⟨h.1 _ _,h.2 _ _⟩

end Blocks
end
end Square39
