module

public import CodeBounds344

@[expose] public section

/-! Transferring a common coordinate shift through the two
reconstruction identities. -/
namespace Rect33.Low
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

namespace Conic
open Two

variable {a : Rect K I} {η : V K}

theorem shift_rows (n : Normal a η) (C D : Left (K:=K)) (x y : Three K)
    (eq : rectWord a η x * a.toCoefficients.gamma C = rectWord a η y * a.toCoefficients.gamma D) :
    x ᵥ* C = y ᵥ* D := by
  apply (dotProductEquiv K (Fin 4)).injective
  apply LinearMap.ext
  intro v
  change (x ᵥ* C) ⬝ᵥ v = (y ᵥ* D) ⬝ᵥ v
  apply smul_left_injective K n.nonzero
  dsimp only
  rw [identity a,identity a]
  apply Finset.sum_congr rfl
  intro i _
  rw [label_eval,label_eval,mul_comm,mul_comm (a.toCoefficients.gamma D i)]
  exact congrArg (fun c : K => c • (a.V i *ᵥ v)) (congrFun eq i)

theorem shift_cols (C D : Left (K:=K)) (x y : Three K)
    (eq : rectWord a η x * a.toCoefficients.gamma C = rectWord a η y * a.toCoefficients.gamma D)
    (z : Z a η) (v : Three K) :
    B a η z x (v ᵥ* C) = B a η z y (v ᵥ* D) := by
  have e : C * realize a η z x = D * realize a η z y := by
    rw [a.rotate.exact_formula,a.rotate.exact_formula (realize a η z y) D]
    apply Finset.sum_congr rfl
    intro i _
    change (a.toCoefficients.beta (realize a η z x) i * a.toCoefficients.gamma C i) • a.U i =
      (a.toCoefficients.beta (realize a η z y) i * a.toCoefficients.gamma D i) • a.U i
    rw [beta_realize,beta_realize,Pi.mul_apply,Pi.mul_apply,
      mul_right_comm,mul_right_comm (rectWord a η y i)]
    exact congrArg (fun c : K => (c*z.val i) • a.U i) (congrFun eq i)
  apply Subtype.ext
  rw [← response_val,← response_val]
  change (v ᵥ* C) ᵥ* realize a η z x = (v ᵥ* D) ᵥ* realize a η z y
  rw [vecMul_vecMul,vecMul_vecMul,e]

theorem triple_sym (t : Triple K (Three K))
    (C D : Left (K:=K)) (n : Normal a η)
    (first : rectWord a η t.q * a.toCoefficients.gamma C =
      rectWord a η t.p * a.toCoefficients.gamma D)
    (second : rectWord a η t.r * a.toCoefficients.gamma C =
      rectWord a η t.q * a.toCoefficients.gamma D) :
    rowLinearEquiv C ∈ jointSymmetrizer (B a η) := by
  intro z u v
  have one := shift_rows n _ _ _ _ first
  have two := shift_rows n _ _ _ _ second
  have left := shift_cols _ _ _ _ first z
  have right := shift_cols _ _ _ _ second z
  have pq : B a η z t.q (t.p ᵥ* C) = B a η z t.p (t.q ᵥ* C) := by rw [left,one]
  have qr : B a η z t.r (t.q ᵥ* C) = B a η z t.q (t.r ᵥ* C) := by rw [right,two]
  have pr : B a η z t.r (t.p ᵥ* C) = B a η z t.p (t.r ᵥ* C) := by
    rw [right,← one,left,two]
  obtain ⟨i,j,k,rfl⟩ := t.span u
  obtain ⟨x,y,w,rfl⟩ := t.span v
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    rowLinearEquiv_apply,Matrix.vecMulLinear_apply,
    pq,qr,pr]
  module

end Conic
end
end Rect33.Low
#print axioms Rect33.Low.Conic.triple_sym
