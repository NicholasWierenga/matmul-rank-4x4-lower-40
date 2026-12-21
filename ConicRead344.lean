module

public import ConicPair344

@[expose] public section

/-! A conic on the support of the first conductor transfers
to a quadratic identity for all physical tests generated there. -/
namespace Rect33.Low
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable {a : Rect K I} {η : V K}

def OnFirst (a : Rect K I) (η : V K) (t : Triple K (Three K)) : Prop :=
  ∀ i, active (D a η) i → rectWord a η t.p i * rectWord a η t.r i = rectWord a η t.q i ^ 2

theorem family_read (a : Rect K I) (η : V K) (d : D a η) (u v : Three K) (x : V K) :
    (Yrect a η d u v ⬝ᵥ x) • η =
      ∑ i, (rectWord a η u i * d.val i * rectWord a η v i) • (a.V i *ᵥ x) := by
  let C := a.conductorMatrix (coordinateHyperplane η) d (hyperplaneInput η u)
  have e := identity a η C v x
  have eq : a.toCoefficients.gamma C = rectWord a η u * d.val :=
    a.gamma_conductorMatrix _ _ _
  have read : Yrect a η d u v = v ᵥ* C := by
    change rowLinearEquiv C v = _
    rw [rowLinearEquiv_apply,vecMulLinear_apply]
  rw [read,e,eq]
  simp only [Pi.mul_apply,label_eval]

theorem family_conic (n : Normal a η) {t : Triple K (Three K)} (ht : OnFirst a η t)
    (d : D a η) : Yrect a η d t.p t.r = Yrect a η d t.q t.q := by
  apply (dotProductEquiv K (Fin 4)).injective
  apply LinearMap.ext
  intro x
  change Yrect a η d t.p t.r ⬝ᵥ x = Yrect a η d t.q t.q ⬝ᵥ x
  apply smul_left_injective K n.nonzero
  dsimp only
  rw [family_read,family_read]
  apply Finset.sum_congr rfl
  intro i _
  by_cases dn : d.val i = 0
  · rw [dn,mul_zero,mul_zero,zero_mul,zero_mul]
  have e := ht i ⟨d.val,d.property,dn⟩
  congr 1
  rw [mul_right_comm,e,sq,mul_right_comm _ (d.val i)]

end
end Rect33.Low
#print axioms Rect33.Low.family_conic
