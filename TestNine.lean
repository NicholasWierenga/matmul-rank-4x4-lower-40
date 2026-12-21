module

public import MatrixFiber
public import InvariantPlane

@[expose] public section

/-! Three of the nine matrix tests vanish on the response plane.
They are independent of all solutions of the compatibility equation
at any rank-two row in the three-dimensional layer. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {U : Set (V K)} {z : V K}
namespace TripleRead
variable (T : TripleRead a η r S)

def cut : InputSpace η →ₗ[K] T.d.range →ₗ[K] coordinateHyperplane η where
  toFun B := B.domRestrict T.d.range
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

include T in
theorem three_rows : finrank K (coordinateHyperplane η) = 3 := by
  have h := hyper_dim _ T.root.win.prep.hη
  omega

include T in
theorem nine : finrank K (InputSpace η) = 9 := by
  unfold InputSpace
  rw [Module.finrank_linearMap,T.three_rows]
  simp [P3]

theorem cut_dim [IsAlgClosed K] : 3 ≤ finrank K T.cut.ker := by
  have h := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=InputSpace η)
    (V₂:=T.d.range →ₗ[K] coordinateHyperplane η) T.cut
  have hi := T.cut.range.finrank_le
  rw [T.nine] at h
  rw [Module.finrank_linearMap,T.three_rows,T.plane_dimension] at hi
  omega

theorem cut_zero {v : V K} (eq : (T.Q v).range = T.d.range)
    {B : InputSpace η} (h : B ∈ T.cut.ker) : T.matrixAt v B = 0 := by
  apply rowLinearEquiv.injective
  rw [map_zero]
  apply LinearMap.ext
  intro x
  rw [rowLinearEquiv_apply,vecMulLinear_apply,T.matrix_row]
  exact congrArg Subtype.val (DFunLike.congr_fun (LinearMap.mem_ker.mp h)
    ⟨_,eq.le (show T.Q v x ∈ (T.Q v).range from ⟨_,rfl⟩)⟩)

theorem cut_bound [IsAlgClosed K] {v : V K} (vn : v ≠ 0) (eq : (T.Q v).range = T.d.range)
    (H : Submodule K (InputSpace η)) (sub : H ≤ (T.compatibilityRow v).ker) :
    finrank K H + 3 ≤ finrank K ↥(H ⊔ T.cut.ker : Submodule K (InputSpace η)) := by
  have dis : H ⊓ T.cut.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro B h
    exact T.detect v vn _ (sub h.1) (T.cut_zero eq h.2)
  have d := Submodule.finrank_sup_add_finrank_inf_eq (K:=K) (V:=InputSpace η) H T.cut.ker
  rw [dis,finrank_bot] at d
  have low := T.cut_dim
  omega

theorem inactive_at {v : V K} (eq : (T.Q v).range = T.d.range)
    {H : Submodule K (InputSpace η)} (sub : H ≤ (T.compatibilityRow v).ker)
    (i : I) (hi : words a η v i = 0) (B : InputSpace η) (h : B ∈ H ⊔ T.cut.ker) :
    a.toCoefficients.beta (T.matrixAt v B) i = 0 := by
  obtain ⟨C,hc,D,hd,rfl⟩ := Submodule.mem_sup.mp h
  rw [map_add,T.cut_zero eq hd,add_zero]
  have p := congrFun ((T.product v C).mp (sub hc)) i
  rw [Pi.mul_apply,Pi.mul_apply,hi,zero_mul] at p
  exact (mul_eq_zero.mp p.symm).resolve_left (T.root.unit i)

end TripleRead
end
end Five39
