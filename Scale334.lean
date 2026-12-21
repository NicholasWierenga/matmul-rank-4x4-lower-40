module

public import Rays334

@[expose] public section

/-! The regularity and cross-ratio conclusions hold on the original
unscaled coefficient matrices with the same atom frame. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Alg K I) (t : Fin 4 → a.PhysicalAtom)
    (f : LastFrame a t) (e : FirstFrame a t) (u : I → Kˣ)

def shift (j : Fin 4) : (a.rescale u).PhysicalAtom := (t j).rescale u

theorem shift_supp (j : Fin 4) : (shift a t u j).support = (t j).support :=
  a.gamma_rescale_support u (t j).test

def shiftF : LastFrame (a.rescale u) (shift a t u) :=
  ⟨f.y,f.biorthogonal,f.expansion⟩

def shiftE : FirstFrame (a.rescale u) (shift a t u) :=
  ⟨e.v,e.regular,e.pair,e.fourth⟩

def scale (i : I) : K := ((u i)⁻¹ : Kˣ).val

theorem scaled_axis (x : P K) (i : I) :
    axis (a.rescale u) (shift a t u) (shiftE a t e u) x i =
    scale u i • ray a t e i x := by
  rw [← ray_axis]
  change frameMap a t e ((scale u i • a.U i) *ᵥ x) = _
  rw [smul_mulVec,map_smul]
  rfl

theorem top_scale (c : K) (v : S K) : topRatio (c • v) = c^2 * topRatio v := by
  simp only [topRatio,Pi.smul_apply,smul_eq_mul]
  ring

theorem bot_scale (c : K) (v : S K) : botRatio (c • v) = c^2 * botRatio v := by
  simp only [botRatio,Pi.smul_apply,smul_eq_mul]
  ring

variable [IsAlgClosed K] (η : P K) (w : Window (a.rescale u) η)
   (hz : finrank K (Z (a.rescale u) η) = 4) (ht : Function.Injective (fun j => (t j).support))
include w hz ht

omit w hz [IsAlgClosed K] in
theorem shift_inj : Function.Injective (fun j => (shift a t u j).support) := by
  intro i j h
  apply ht
  exact (shift_supp a t u i).symm.trans (h.trans (shift_supp a t u j))

omit w hz ht [IsAlgClosed K] in
theorem shift_res (i : I) (hi : Residual a t i) :
    Residual (a.rescale u) (shift a t u) i := by
  intro j
  rw [shift_supp]
  exact hi j

include f in
theorem ray_inj (i : I) (hi : Residual a t i) :
    Function.Injective (ray a t e i η) := by
  have h := axis_inj (a.rescale u) (shift a t u) (shiftF a t f u) (shiftE a t e u) η w hz
    (shift_inj a t u ht) i (shift_res a t u i hi)
  rw [scaled_axis] at h
  intro j k eq
  apply h
  rw [Pi.smul_apply,Pi.smul_apply,eq]

theorem ray_uniform (hg : GoodPlane a t f η) (i j : I)
    (hi : Residual a t i) (hj : Residual a t j) :
    topRatio (ray a t e i η) * botRatio (ray a t e j η) =
    topRatio (ray a t e j η) * botRatio (ray a t e i η) := by
  have h := uniform (a.rescale u) (shift a t u) (shiftF a t f u) (shiftE a t e u) η w hz
    (shift_inj a t u ht) hg i j (shift_res a t u i hi) (shift_res a t u j hj)
  rw [scaled_axis,scaled_axis,top_scale,top_scale,bot_scale,bot_scale] at h
  have ns (k : I) : scale u k ≠ 0 := Units.ne_zero _
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (ns i)) (pow_ne_zero 2 (ns j)))
  linear_combination h

end
end Rank334

#print axioms Rank334.ray_uniform
#print axioms Rank334.ray_inj
