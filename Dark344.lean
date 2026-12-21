module

public import RowCode344
public import Triad344

@[expose] public section

/-! At most two labels vanish on the whole argument plane. Their
second coefficient rows lie in the removed line. -/
namespace Rect33.Eighteen
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] {a : Rect K I} {η : V K}

variable {H : Submodule K (Three K)} {b : V K} {E : Basis3 K} (D : Triad a η H b E)
    [IsAlgClosed K] (hr : Fintype.card I = 32) (n : Normal a η)
    (z : 7 ≤ finrank K (Z a η))
include D

omit [IsAlgClosed K] in
theorem row_mem (v : Three K) (hv : v ∈ H) (w : Z a η) :
    rectWord a η v * w.val ∈ rowCode a η (Submodule.span K {b}) := by
  let F := (realize a η w v).vecMulLinear.codRestrict (coordinateHyperplane η)
    (fun x => (mem_matricesInto _ _).mp (realize_mem _ _ w v) ⟨x,rfl⟩)
  refine ⟨F,?_,?_⟩
  · change F ∈ Rank38.smallRows η (Submodule.span K {b})
    rw [Rank38.smallRows,Submodule.mem_iInf]
    intro x
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change response a η v x.val w = 0
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp x.property
    rw [← ht,map_smul,D.kill v hv,smul_zero]
    rfl
  have eq : (coordinateHyperplane η).subtype.comp F = rowLinearEquiv (realize a η w v) := by
    rw [rowLinearEquiv_apply];rfl
  change a.toCoefficients.beta (rowLinearEquiv.symm ((coordinateHyperplane η).subtype.comp F)) = _
  rw [eq,LinearEquiv.symm_apply_apply]
  exact beta_realize a η w v

include hr n z
theorem dark_rows (i : I) (hi : i ∈ dark a η H) :
    a.V i ∈ matricesInto (S:=Fin 4) (Submodule.span K {b}) := by
  apply missing_rows a η n.nonzero n.regular _ (by rw [finrank_span_singleton D.bn];decide)
  let L := Submodule.span K {b}
  let C := rowCode a η L
  let T := (LinearMap.proj i : (I → K) →ₗ[K] K).ker
  have cap : finrank K C ≤ 9 := by
    apply (Submodule.finrank_map_le _ _).trans
    apply (Rank38.smallRows_dim η n.nonzero L).trans
    rw [show finrank K L = 1 from finrank_span_singleton D.bn]
  have big : 9 ≤ finrank K (C ⊓ T : Submodule K (I → K)) := by
    apply more_than_eight n (high_zero hr n z).2 H D.dh
    intro v hv w
    refine ⟨row_mem D v hv w,?_⟩
    change rectWord a η v i * w.val i = 0
    rw [hi v hv,zero_mul]
  have sub : C ≤ T := inf_eq_left.mp
    (Submodule.eq_of_le_of_finrank_le (show C ⊓ T ≤ C from inf_le_left) (cap.trans big))
  rintro ⟨x,hx,ne⟩
  exact ne (sub hx)

theorem dark_size : (dark a η H).ncard ≤ 2 :=
  second_row_line a hr _ _ (dark_rows D hr n z) (finrank_span_singleton D.bn)

theorem dark_zero (i : I) (hi : i ∈ dark a η H) (B : Left (K:=K)) :
    a.toCoefficients.beta (includeRow (Submodule.span K {b}) * B) i = 0 := by
  let L := Submodule.span K {b}
  have sub : (a.V i).vecMulLinear.range ≤ (includeRow L).vecMulLinear.ker := by
    rw [← (chart_id L (finrank_span_singleton D.bn)).2]
    exact (mem_matricesInto _ _).mp (dark_rows D hr n z i hi)
  have zero : a.V i * includeRow L = 0 := by
    apply rowLinearEquiv.injective
    rw [rowLinearEquiv_apply,rowLinear_mul,map_zero]
    apply LinearMap.ext
    intro x
    exact LinearMap.mem_ker.mp (sub ⟨x,rfl⟩)
  change trace (a.V i * (includeRow L * B)) = 0
  rw [← Matrix.mul_assoc,zero,Matrix.zero_mul,trace_zero]

end
end Rect33.Eighteen

#print axioms Rect33.Eighteen.dark_zero
#print axioms Rect33.Eighteen.dark_size

