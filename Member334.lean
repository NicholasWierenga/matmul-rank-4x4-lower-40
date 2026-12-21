module

public import Eval334

@[expose] public section

/-! A three-dimensional space of maps from four dimensions to two
with a common plane in the kernel contains a surjective member.
This excludes even a single second-conductor word annihilating a
blocked plane in the positive-growth case. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

section
variable {F : Type*} [AddCommGroup F] [Module K F] [FiniteDimensional K F]

theorem full_member (B : P K →ₗ[K] S K →ₗ[K] F) (bi : Function.Injective B)
    (df : finrank K F = 2) (L : Submodule K (S K)) (dl : finrank K L = 2)
    (kill : ∀ u, L ≤ (B u).ker) : ∃ u, (B u).ker = L := by
  let e := LinearEquiv.ofFinrankEq F (Fin 2 → K) (R := K) (by simp [df])
  let G := (e.toLinearMap.compRight K).comp B
  have gh (u : P K) : (G u).ker = (B u).ker := by
    ext x
    exact ⟨fun h => e.injective ((show e (B u x) = 0 from h).trans (map_zero _).symm),
      fun h => (congrArg e (LinearMap.mem_ker.mp h)).trans (map_zero _)⟩
  have gi : Function.Injective G := by
    intro x y h
    apply bi
    apply LinearMap.ext
    intro v
    exact e.injective (DFunLike.congr_fun h v)
  let T := G.range.map rowLinearEquiv.symm.toLinearMap
  by_contra! none
  have rank (A) (ha : A ∈ T) : A.rank ≤ 1 := by
    obtain ⟨_,⟨u,rfl⟩,rfl⟩ := ha
    have dim := (G u).finrank_range_add_finrank_ker
    rw [gh,show finrank K (S K) = 4 by simp [S]] at dim
    have h := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (kill u) (Ne.symm (none u)))
    rw [matrix_rank_eq_finrank_rowRange,← rowLinearEquiv_apply]
    change finrank K (rowLinearEquiv (rowLinearEquiv.symm (G u))).range ≤ 1
    rw [LinearEquiv.apply_symm_apply]
    omega
  rcases rank_le_one_space_common_factor T rank with ⟨x,hx⟩ | ⟨y,hy⟩
  · let H := (dotProductBilin K K x).ker
    have zero (u : P K) : H ≤ (G u).ker := by
      intro v hv
      obtain ⟨y,he⟩ := hx _ ⟨_,⟨u,rfl⟩,rfl⟩
      have hz : G u = rowLinearEquiv (vecMulVec x y) := by
        rw [he];exact (rowLinearEquiv.apply_symm_apply (G u)).symm
      rw [hz,LinearMap.mem_ker,rowLinearEquiv_apply,Matrix.vecMulLinear_apply,
        vecMul_vecMulVec,dotProduct_comm,show x ⬝ᵥ v = 0 from hv,zero_smul]
    have dh : 3 ≤ finrank K H := by
      have h := (dotProductBilin K K x).finrank_range_add_finrank_ker
      have d := (dotProductBilin K K x).range.finrank_le
      rw [finrank_self] at d
      rw [show finrank K (Fin 4 → K) = 4 by simp] at h
      unfold H
      omega
    have cap := finrank_le_annihilator_capacity H ⊤ G gi (fun _ => le_top) zero
    rw [finrank_top,show finrank K (P K) = 3 by simp [P],
      show finrank K (S K) = 4 by simp [S],show finrank K (Fin 2 → K) = 2 by simp] at cap
    omega
  · let H := Submodule.span K {y}
    have into (u : P K) : (G u).range ≤ H := by
      rintro _ ⟨v,rfl⟩
      obtain ⟨x,he⟩ := hy _ ⟨_,⟨u,rfl⟩,rfl⟩
      have hz : G u = rowLinearEquiv (vecMulVec x y) := by
        rw [he];exact (rowLinearEquiv.apply_symm_apply (G u)).symm
      rw [hz,rowLinearEquiv_apply,Matrix.vecMulLinear_apply,vecMul_vecMulVec]
      exact H.smul_mem _ (Submodule.subset_span (Set.mem_singleton _))
    have small : finrank K H ≤ 1 := by
      by_cases yz : y = 0
      · unfold H
        rw [yz,Submodule.span_zero_singleton,finrank_bot]; decide
      exact (finrank_span_singleton yz).le
    have cap := finrank_le_annihilator_capacity L H G gi into (fun u => by rw [gh];exact kill u)
    rw [dl,show finrank K (P K) = 3 by simp [P],show finrank K (S K) = 4 by simp [S]] at cap
    omega

end

variable [IsAlgClosed K] (a : Alg K I) (η : P K)

theorem no_missing (w : Window a η)
    (growth : finrank K (E a η) = finrank K (D a η) + 1)
    (u : P K) (un : u ≠ 0)
    (L : Submodule K (S K)) (dl : finrank K L = 2)
    (hl : L ≤ blocked (a.secondConductorIntoFamily η) u)
    (z : Z a η) (kill : ∀ v, L ≤ (a.secondConductorIntoFamily η z v).ker) : z = 0 := by
  have low := w.low
  have high := w.ehigh
  have d := w.dlow
  have he : 5 ≤ finrank K (E a η) := by omega
  have hz : 3 ≤ finrank K (Z a η) := by omega
  let B := a.secondConductorIntoFamily η
  by_contra zn
  have nz := a.secondConductorIntoFamily_nz η w.nonzero w.one w.nz
  have inj : Function.Injective (B z) := by
    intro x y h
    exact sub_eq_zero.mp ((nz z (x-y) (by rw [map_sub,h,sub_self])).resolve_left zn)
  obtain ⟨v,hv⟩ := full_member (B z) inj (dimF η w.nonzero) L dl kill
  let G := H a η
  let _ : AddCommGroup G := Submodule.addCommGroup (R := K) (M := P K →ₗ[K] S K) _
  let r : G →ₗ[K] S K ⧸ L := L.mkQ.comp ((LinearMap.applyₗ v).comp G.subtype)
  have small := r.range.finrank_le
  rw [Submodule.finrank_quotient,dl,show finrank K (S K) = 4 by simp [S]] at small
  have rd := r.finrank_range_add_finrank_ker
  have dg : 5 ≤ finrank K G := he.trans_eq (dim_H a η).symm
  let Y := r.ker.map G.subtype
  have ys : Y ≤ H a η := by rintro _ ⟨C,_,rfl⟩; exact C.property
  have yz : ∀ C ∈ Y, C u = 0 := by
    rintro _ ⟨C,hC,rfl⟩
    have cv : C.val v ∈ L := (Submodule.Quotient.mk_eq_zero L).mp hC
    have sym : C.val ∈ jointSymmetrizer B := H_sym a η w.nonzero C.property
    have into (t : P K) : C.val t ∈ L := by
      rw [← hv,LinearMap.mem_ker,sym z v t]
      exact kill t cv
    apply no_common a η w he hz
    intro z' t
    change B z' t (C.val u) = 0
    rw [sym z' t u]
    exact mem_blocked.mp (hl (into t)) z'
  have cap := evaluation_kernel a η w growth u un Y ys yz
  unfold Y at cap
  rw [Submodule.finrank_map_subtype_eq] at cap
  change finrank K r.ker ≤ 2 at cap
  omega

end
end Rank334

#print axioms Rank334.no_missing

