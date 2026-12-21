module

public import MatrixFiber

@[expose] public section

/-! Recover a test on the response space from its physical matrix
at the chosen row. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {U : Set (V K)} {z : V K}
namespace TripleRead
variable (T : TripleRead a η r S)

variable (H : Submodule K (I → K))
variable (hr : ∀ z ∈ H, words a η r * z ∈ B0 a η)

def decode (hr : ∀ z ∈ H, words a η r * z ∈ B0 a η) :
    H →ₗ[K] InputSpace η where
  toFun z := ((block a η z.val r).vecMulLinear.comp T.σ).codRestrict _ (fun x =>
    (mem_matricesInto _ _).mp (recover_block (hr z.val z.property)).2 ⟨T.σ x,rfl⟩)
  map_add' z w := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change T.σ x ᵥ* block a η (z.val+w.val) r =
      T.σ x ᵥ* block a η z.val r + T.σ x ᵥ* block a η w.val r
    rw [map_add,LinearMap.add_apply,vecMul_add]
  map_smul' c z := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change T.σ x ᵥ* block a η (c • z.val) r = c • (T.σ x ᵥ* block a η z.val r)
    rw [map_smul,LinearMap.smul_apply,vecMul_smul]

theorem decode_row (z : H) (v x : V K) :
    x ᵥ* T.matrixAt v (T.decode H hr z) = T.σ (T.Q v x) ᵥ* block a η z.val r := T.matrix_row _ _ _

theorem decode_full (sub : H ≤ fullZ a η) (z : H) (v : V K) :
    T.matrixAt v (T.decode H hr z) = block a η z.val v := by
  apply rowLinearEquiv.injective
  apply LinearMap.ext
  intro x
  rw [rowLinearEquiv_apply,rowLinearEquiv_apply,vecMulLinear_apply,vecMulLinear_apply,
    T.decode_row]
  have eq : response a η r (T.σ (T.Q v x)) = response a η v x := by
    rw [← T.out,← T.out,T.lift]
  exact DFunLike.congr_fun eq ⟨_,sub z.property⟩

variable (killed : ∀ z ∈ H, T.l ᵥ* block a η z r = 0)
include killed

theorem decode_unit (z : H) :
    T.matrixAt r (T.decode H hr z) = block a η z.val r := by
  apply rowLinearEquiv.injective
  apply LinearMap.ext
  intro x
  rw [rowLinearEquiv_apply,rowLinearEquiv_apply,vecMulLinear_apply,vecMulLinear_apply,
    T.decode_row]
  obtain ⟨c,h⟩ := T.adjust x
  have e := congrArg (fun p => p ᵥ* block a η z.val r) h
  change (T.σ (T.Q r x) + c • T.l) ᵥ* block a η z.val r = _ at e
  rw [add_vecMul,smul_vecMul,killed _ z.property,smul_zero,add_zero] at e
  exact e

theorem decode_inj : Function.Injective (T.decode H hr) := by
  intro z w e
  have h : block a η z.val r = block a η w.val r := by
    rw [← T.decode_unit H hr killed z,← T.decode_unit H hr killed w,e]
  have prod : words a η r * z.val = words a η r * w.val := by
    rw [← (recover_block (hr z.val z.property)).1,← (recover_block (hr w.val w.property)).1,h]
  apply Subtype.ext
  funext i
  exact mul_left_cancel₀ (T.root.unit i) (congrFun prod i)

theorem decode_pair (v : V K) (hs : ∀ z ∈ H, words a η v * z ∈ B0 a η)
    (D : Located a η f) (e : D.row = r) (hv : f ⬝ᵥ v = 0) (p : OnPair a η r v (D.ops v))
    (z : H) : T.matrixAt v (T.decode H hr z) = block a η z.val v := by
  apply rowLinearEquiv.injective
  apply LinearMap.ext
  intro x
  rw [rowLinearEquiv_apply,rowLinearEquiv_apply,vecMulLinear_apply,vecMulLinear_apply,
    ← p z.val (hr z.val z.property) (hs z.val z.property) x,
    ← T.decode_unit H hr killed z,T.matrix_row,T.matrix_row,T.act D e _ hv]

end TripleRead
end
end Five39
