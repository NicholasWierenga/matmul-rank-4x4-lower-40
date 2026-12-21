module

public import Commute

@[expose] public section

/-! The same coordinate operator acts on all second tests over the
two-dimensional slice, including those that need not extend. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}

theorem mutual_pair (d : D3 a η J) {v : P3 K} {z : I → K} {B C : M4 K}
    (hb : a.toCoefficients.beta B = word a η J u * z)
    (hc : a.toCoefficients.beta C = word a η J v * z) :
    first a η J d u * C = first a η J d v * B := by
  rw [a.rotate.exact_formula,a.rotate.exact_formula]
  apply Finset.sum_congr rfl
  intro i _
  change (a.toCoefficients.beta C i * a.toCoefficients.gamma (first a η J d u) i) • a.U i =
    (a.toCoefficients.beta B i * a.toCoefficients.gamma (first a η J d v) i) • a.U i
  simp only [hb,hc,gamma_first,Pi.mul_apply]
  congr 1
  ring

namespace Corner
variable (c : Corner a η J u)
include c

omit c in
theorem base_row (d : D3 a η J) :
    base a η J u d = (u ᵥ* J) ᵥ* first a η J d u := by
  change u ᵥ* (J * first a η J d u) = _
  rw [vecMul_vecMul]

theorem plane_move [IsAlgClosed K] {v : P3 K} (ind : Independent u v)
    {z : I → K} {B C : M4 K}
    (hb : a.toCoefficients.beta B = word a η J u * z)
    (hc : a.toCoefficients.beta C = word a η J v * z)
    (x : V K) : c.op v x ᵥ* B = x ᵥ* C := by
  have ok (d : D3 a η J) (p : V K) :
      c.op v (p ᵥ* first a η J d u) ᵥ* B = (p ᵥ* first a η J d u) ᵥ* C := by
    rw [lift_action,vecMul_vecMul,vecMul_vecMul,mutual_pair _ hb hc]
  have h := (c.fill v ind).ge (show x ∈ (⊤ : Submodule K (V K)) from trivial)
  obtain ⟨_,⟨d,rfl⟩,_,⟨_,⟨e,rfl⟩,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
  rw [map_add,add_vecMul,add_vecMul,base_row d,base_row e,c.lift_action v e,
    reciprocity a η J c.nz e u v,ok,ok]

end Corner
end
end Five39
