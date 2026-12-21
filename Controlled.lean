module

public import GeneralFive
public import BudgetAt

@[expose] public section

/-! At a blocked row the combined tests account for only one
dimension of evaluation. The remaining two are required, which
forces all zero-evaluating labels to be combined tests. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

section
variable {X Z : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Z] [Module K Z]

omit [Fintype I] in
theorem count_kernel (T : X →ₗ[K] Z) (W : Submodule K X) :
    finrank K (W.map T) + finrank K ↥(W ⊓ T.ker : Submodule K X) = finrank K W := by
  let F := T.domRestrict W
  have eq : F.ker.map W.subtype = W ⊓ T.ker := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨h,k⟩
      exact ⟨⟨x,h⟩,k,rfl⟩
  rw [← eq,Submodule.finrank_map_subtype_eq,← LinearMap.range_domRestrict]
  exact F.finrank_range_add_finrank_ker

omit [Fintype I] in
theorem tight (T : X →ₗ[K] Z) (U W : Submodule K X) (sub : U ≤ W)
    (du : finrank K U = 24) (dw : finrank K W ≤ 26)
    (low : finrank K (U.map T) ≤ 1) (high : 3 ≤ finrank K (W.map T)) :
    finrank K (W.map T) = 3 ∧ (W ⊓ T.ker : Submodule K X) ≤ U := by
  have le := inf_le_inf_left (α:=Submodule K X) T.ker sub
  rw [inf_comm T.ker,inf_comm T.ker] at le
  have l := Submodule.finrank_mono le
  have h := count_kernel T U
  have k := count_kernel T W
  have e := Submodule.eq_of_le_of_finrank_le le (by omega)
  exact ⟨by omega,e.ge.trans inf_le_left⟩
end

open scoped Classical
variable {R : Test K} {b : V K}
theorem combined_size (d : finrank K (planeValues a η) = 5)
    (v : V K) (hv : finrank K (response a η v).ker ≤ 1) :
    finrank K (combined a η) = 24 := by
  let _ : AddCommGroup (Double K) := LinearMap.addCommGroup
  have zero : (probes a η).range ⊓ (diagonal K).range = (⊥ : Submodule K (Double K)) := by
    apply eq_bot_iff.mpr
    rintro _ ⟨h,⟨s,rfl⟩⟩
    rw [diagonal_disjoint d.le v hv s h,map_zero]
    exact Submodule.zero_mem _
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (K:=K) (V:=Double K)
    (probes a η).range (diagonal K).range
  rw [zero,finrank_bot,probe_size,d,LinearMap.finrank_range_of_inj diagonal_inj,
    show finrank K (V K) = 4 by simp [V]] at eq
  exact Nat.add_right_cancel (show finrank K (combined a η) + 0 = 24+0 from eq)

theorem combined_row (vn : r ≠ 0) (e : response a η r b = 0) :
    finrank K ((combined a η).map (readAt r b)) ≤ 1 := by
  have sub : (combined a η).map (readAt r b) ≤ Submodule.span K {r} := by
    rintro _ ⟨X,hX,rfl⟩
    obtain ⟨_,⟨R,rfl⟩,_,⟨s,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hX
    rw [map_add]
    change R (normalizedRead a η r b) + (s ⬝ᵥ b) • r ∈ _
    rw [show normalizedRead a η r b = 0 from Subtype.ext e,map_zero,zero_add]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  exact (Submodule.finrank_mono sub).trans_eq (finrank_span_singleton vn)

theorem control [Infinite K] (rd : Ready a η J R f) (hr : Fintype.card I = 38)
    (d : finrank K (planeValues a η) = 5)
    (un : u ≠ 0) (bn : b ≠ 0) (kill : response a η (u ᵥ* J) b = 0)
    (cap : finrank K (response a η (u ᵥ* J)).ker ≤ 1) :
    finrank K (evaluatedDual a η (u ᵥ* J) b) = 3 ∧
    ∀ i, words a η (u ᵥ* J) i = 0 → dualTest a η (Pi.single i 1) ∈ combined a η := by
  let _ : AddCommGroup (Double K) := LinearMap.addCommGroup
  have vn : u ᵥ* J ≠ 0 := fun h => un (rows_inj _ _ rd.core.hR (h.trans J.vecMulLinear.map_zero.symm))
  obtain ⟨dim,sub⟩ := tight (K:=K) (X:=Double K) (Z:=V K) (readAt (u ᵥ* J) b)
    (combined a η) (dualTest a η).range (combined_sub rd.core.hη)
    (combined_size d _ cap) (dual_upper rd.core.hη hr) (combined_row vn kill)
    (eval_lower rd hr un bn)
  refine ⟨dim,fun i hi => sub ⟨⟨_,rfl⟩,?_⟩⟩
  change readAt (u ᵥ* J) b (dualTest a η (Pi.single i 1)) = 0
  rw [atom,hi,zero_smul]

end
end High39
