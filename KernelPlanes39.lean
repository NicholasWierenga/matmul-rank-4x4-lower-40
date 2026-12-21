module

public import LinesAt39

@[expose] public section

/-! A generic column retains the three-kernel obstruction
at length 39. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

variable (a : Square K I)
section
variable (hr : Fintype.card I = 39) (small : ∀ i, rowRank a i ≤ 2)

include hr small in
theorem escapes (W : Submodule K (V K)) (dw : finrank K W = 3) :
    ∃ i, rowRank a i = 2 ∧ ¬ rowKernel a i ≤ W := by
  by_contra! h
  have le : ∑ i, finrank K (rowImage a i W) ≤ ∑ _i : I, 1 := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : rowRank a i = 2
    · exact limited _ _ _ dw hi (h i hi)
    exact (image_le _ _ _).trans (by have := small i;omega)
  have lo := (crossed a W).trans le
  simp [hr,dw] at lo

include hr small in
theorem many_two : 25 ≤ {i | rowRank a i = 2}.ncard := by
  classical
  let G := {i | rowRank a i = 2}
  have le : ∑ i, finrank K (rowImage a i ⊤) ≤
      ∑ i : I, (1 + if i ∈ G then 1 else 0) := by
    apply Finset.sum_le_sum
    intro i _
    apply (image_le _ _ _).trans
    split
    · exact small i
    · next h => exact Nat.le_of_lt_succ (lt_of_le_of_ne (small i) h)
  have h := (crossed a ⊤).trans le
  rw [finrank_top,show finrank K (V K) = 4 by simp [V],Finset.sum_add_distrib] at h
  have cnt : (∑ i, if i ∈ G then 1 else (0 : ℕ)) = G.ncard := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    exact (Set.ncard_coe_finset (Finset.univ.filter (fun i => i ∈ G))).symm.trans
      (congrArg Set.ncard (by ext;simp))
  rw [cnt,Finset.sum_const,Finset.card_univ,hr,smul_eq_mul] at h
  change 25 ≤ G.ncard
  omega

include hr in
theorem same_kernel [Infinite K] (hn : a.toCoefficients.NonzeroTerms)
    (W : Submodule K (V K)) (dw : finrank K W = 2) :
    {i | rowKernel a i = W}.ncard ≤ 7 := by
  have nz : a.rotate.toCoefficients.NonzeroTerms := fun i =>
    ⟨(hn i).2.1,(hn i).2.2,(hn i).1⟩
  have dc : finrank K (coordinateOrthogonal W) = 2 := by
    rw [finrank_coordinateOrthogonal,dw,Fintype.card_fin]
  apply Length39.plane_count a.rotate nz hr.le _ _ dc
  intro i hi
  apply (mem_matricesInto _ _).mpr
  rintro _ ⟨x,rfl⟩
  intro y hy
  have m : y ∈ rowKernel a i := (show rowKernel a i = W from hi).ge hy
  change y ⬝ᵥ (x ᵥ* (a.V i).transpose) = 0
  rw [vecMul_transpose,dotProduct_mulVec,show y ᵥ* a.V i = 0 from m,zero_dotProduct]


end

section
variable [Infinite K] (hn : a.toCoefficients.NonzeroTerms) (hr : Fintype.card I = 39)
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
  obtain ⟨k,hk,notin⟩ := escapes a hr small W dw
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

theorem thin_open [Infinite K] (hn : a.toCoefficients.NonzeroTerms) (hr : Fintype.card I = 39) :
    ∃ S : Set (V K), OpenLine K S ∧ S.Nonempty ∧ ∀ y ∈ S, Thin a y := by
  by_cases small : ∀ i, rowRank a i ≤ 2
  case neg =>
    push Not at small
    obtain ⟨i,hi⟩ := small
    exact high_rows a i hi
  obtain ⟨i,j,k,da,db,dc,ab,ac,bc,full⟩ := three_kernels a hn hr small
  obtain ⟨θ,inj⟩ := some_probe _ _ _ da db dc ab ac bc full
  refine ⟨_,probe_open (rowKernel a i) (rowKernel a j) (rowKernel a k),⟨θ,inj⟩,?_⟩
  intro y hy H dh sub all
  exact all k (avoids_one _ _ _ y hy H dh sub (all i) (all j))


end
end Length39
