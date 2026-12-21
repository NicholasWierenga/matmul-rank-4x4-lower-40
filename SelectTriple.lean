module

public import RowsCount

@[expose] public section

/-! Choose three distinct rank-two kernels with four-dimensional sum. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)

variable [Infinite K] (hn : a.toCoefficients.NonzeroTerms) (hr : Fintype.card I = 38)
variable (small : ∀ i, rowRank a i ≤ 2)
include hn hr small

theorem another_kernel (A B : Submodule K (V K)) (da : finrank K A = 2)
    (db : finrank K B = 2) : ∃ i, rowRank a i = 2 ∧ A ≠ rowKernel a i ∧ B ≠ rowKernel a i := by
  by_contra! all
  have sub : {i | rowRank a i = 2} ⊆ {i | rowKernel a i = A} ∪ {i | rowKernel a i = B} := by
    intro i hi
    by_cases h : A = rowKernel a i
    · exact Or.inl h.symm
    exact Or.inr (all i hi h).symm
  have hi := ((many_two a hr small).trans (Set.ncard_le_ncard sub)).trans (Set.ncard_union_le _ _)
  have low := hi.trans (Nat.add_le_add (same_kernel a hr hn A da) (same_kernel a hr hn B db))
  omega

theorem three_kernels :
    ∃ i j k : I, finrank K (rowKernel a i) = 2 ∧ finrank K (rowKernel a j) = 2 ∧
      finrank K (rowKernel a k) = 2 ∧ rowKernel a i ≠ rowKernel a j ∧
      rowKernel a i ≠ rowKernel a k ∧ rowKernel a j ≠ rowKernel a k ∧
      (rowKernel a i ⊔ rowKernel a j) ⊔ rowKernel a k = ⊤ := by
  have nonempty : {i | rowRank a i = 2}.Nonempty :=
    by
      by_contra h
      have n := many_two a hr small
      rw [Set.not_nonempty_iff_eq_empty.mp h,Set.ncard_empty] at n
      omega
  obtain ⟨i,hi⟩ := nonempty
  change rowRank a i = 2 at hi
  have da : finrank K (rowKernel a i) = 2 := by have := kernel_eq a i;omega
  obtain ⟨j,hj,ab,_⟩ := another_kernel a hn hr small _ _ da da
  have db : finrank K (rowKernel a j) = 2 := by have := kernel_eq a j;omega
  let W := rowKernel a i ⊔ rowKernel a j
  by_cases full : W = ⊤
  · obtain ⟨k,hk,ac,bc⟩ := another_kernel a hn hr small _ _ da db
    have dc : finrank K (rowKernel a k) = 2 := by have := kernel_eq a k;omega
    exact ⟨i,j,k,da,db,dc,ab,ac,bc,top_unique (full.ge.trans le_sup_left)⟩
  have dv : finrank K (V K) = 4 := by simp [V]
  have dw : finrank K W = 3 := by
    have lo : rowKernel a i < W := by
      apply lt_of_le_of_ne le_sup_left
      intro e
      exact ab (Submodule.eq_of_le_of_finrank_le (show rowKernel a j ≤ rowKernel a i by
        rw [e];exact le_sup_right) (by rw [da,db])).symm
    have low := Submodule.finrank_lt_finrank_of_lt lo
    have high := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr full)
    rw [finrank_top,dv] at high
    omega
  obtain ⟨k,hk,notin⟩ := outside a hr small W dw
  have dc : finrank K (rowKernel a k) = 2 := by have := kernel_eq a k;omega
  refine ⟨i,j,k,da,db,dc,ab,fun e => notin (e.ge.trans le_sup_left),
    fun e => notin (e.ge.trans le_sup_right),?_⟩
  have lo := Submodule.finrank_lt_finrank_of_lt (show W < W ⊔ rowKernel a k from
    lt_of_le_not_ge le_sup_left (fun he => notin (le_sup_right.trans he)))
  apply Submodule.eq_top_of_finrank_eq
  have hi := (W ⊔ rowKernel a k).finrank_le
  apply le_antisymm hi
  rw [dv]
  rw [dw] at lo
  exact lo

end
end Moving39
