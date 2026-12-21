module

public import Active334

@[expose] public section

/-! Comparing the two complementary lifts produces a single operator.
Every residual second coefficient is an eigenvector for its dual. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Alg K I) (t : Fin 4 → a.PhysicalAtom)
    (f : LastFrame a t) (e : FirstFrame a t) (η : P K)

def topRatio (x : Fin 4 → K) := x 2 * (x 0 - x 1)
def botRatio (x : Fin 4 → K) := x 1 * (x 0 - x 2)

theorem bot_ne (x : Fin 4 → K) (inj : Function.Injective x) (z : x 3 = 0) :
    botRatio x ≠ 0 := by
  apply mul_ne_zero _ (sub_ne_zero.mpr (inj.ne (by decide)))
  exact fun h => (by decide : (1 : Fin 4) ≠ 3) (inj (h.trans z.symm))

theorem lift_scaled (w : Window a η) (r : Fin 4)
    (L R : coordinateHyperplane η →ₗ[K] Z a η)
    (l0 : ∀ x, atomWord a η (t 0) (L x) = x)
    (l3 : ∀ x, atomWord a η (t 3) (L x) = 0)
    (r0 : ∀ x, atomWord a η (t 0) (R x) = 0)
    (r3 : ∀ x, atomWord a η (t 3) (R x) = x)
    (T : coordinateHyperplane η ≃ₗ[K] coordinateHyperplane η)
    (hT : ∀ y, atomWord a η (t r) (L (T y)) = atomWord a η (t r) (R y))
    (i : I) (y : coordinateHyperplane η) :
    axis a t e η i r * (side a t e 0 * part a t f η i 0 (T y)) =
      (axis a t e η i 0 - axis a t e η i r) * (side a t e 3 * part a t f η i 3 y) := by
  let A := axis a t e η i
  have he (j) (z) :
      side a t e j * part a t f η i j (atomWord a η (t j) z) -
      side a t e 3 * part a t f η i 3 (atomWord a η (t 3) z) = A j * z.val i := by
    have h := system_scalar a t f e η w i j z
    have h3 := system_scalar a t f e η w i 3 z
    change _ + _ = (0 : K) * z.val i at h3
    rw [zero_mul] at h3
    unfold A
    rw [← h]
    rw [eq_neg_of_add_eq_zero_right h3,sub_eq_add_neg]
    rfl
  have a0 := he 0 (L (T y))
  have b0 := he 0 (R y)
  have ar := he r (L (T y))
  have br := he r (R y)
  rw [l0,l3,map_zero,mul_zero,sub_zero] at a0
  rw [r0,r3,map_zero,mul_zero,zero_sub] at b0
  rw [l3,map_zero,mul_zero,sub_zero,hT] at ar
  rw [r3,ar] at br
  change A r * _ = (A 0 - A r) * _
  rw [a0]
  linear_combination A 0 * br - A r * b0

variable [IsAlgClosed K] (w : Window a η) (hz : finrank K (Z a η) = 4)
  (ht : Function.Injective (fun j => (t j).support))
include w hz ht

theorem ratio_operator :
    ∃ T : coordinateHyperplane η ≃ₗ[K] coordinateHyperplane η,
    ∀ i : I, ∀ x, botRatio (axis a t e η i) * part a t f η i 0 (T x) =
      topRatio (axis a t e η i) * part a t f η i 0 x := by
  obtain ⟨L,l0,l3,lt⟩ := pair_lift a t η w hz ht 0 3 (by decide)
  obtain ⟨R,r3,r0,rt⟩ := pair_lift a t η w hz ht 3 0 (by decide)
  have aux (r : Fin 4) (h0 : r ≠ 0) (h3 : r ≠ 3) :
      ∃ T : coordinateHyperplane η ≃ₗ[K] coordinateHyperplane η,
      ∀ y, atomWord a η (t r) (L (T y)) = atomWord a η (t r) (R y) := by
    let U := LinearEquiv.ofBijective _ (lt r h3)
    let V := LinearEquiv.ofBijective _ (rt r h0)
    exact ⟨V.trans U.symm, fun y => U.apply_symm_apply (V y)⟩
  obtain ⟨T,hT⟩ := aux 1 (by decide) (by decide)
  obtain ⟨G,hG⟩ := aux 2 (by decide) (by decide)
  refine ⟨G.symm.trans T,?_⟩
  intro i x
  have h := lift_scaled a t f e η w 1 L R l0 l3 r0 r3 T hT i (G.symm x)
  have g := lift_scaled a t f e η w 2 L R l0 l3 r0 r3 G hG i (G.symm x)
  rw [G.apply_symm_apply] at g
  apply mul_left_cancel₀ (side_ne a t e 0)
  unfold topRatio botRatio
  rw [LinearEquiv.trans_apply]
  linear_combination (axis a t e η i 0 - axis a t e η i 2) * h -
    (axis a t e η i 0 - axis a t e η i 1) * g

end
end Rank334

#print axioms Rank334.ratio_operator
