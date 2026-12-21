module

public import RestrictedCross

@[expose] public section

/-! A supply of distinct rank-two kernels and an obstruction to
their all lying in one three-space. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)

variable (hr : Fintype.card I = 38)
variable (small : ∀ i, rowRank a i ≤ 2)

theorem kernel_eq (i : I) : rowRank a i + finrank K (rowKernel a i) = 4 := by
  have h := (a.V i).vecMulLinear.finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card,Fintype.card_fin] at h
  exact h

theorem image_le (i : I) (W : Submodule K (V K)) :
    finrank K (rowImage a i W) ≤ rowRank a i := by
  apply Submodule.finrank_mono
  rintro _ ⟨x,_,rfl⟩
  exact ⟨x,rfl⟩

theorem limited (i : I) (W : Submodule K (V K)) (dw : finrank K W = 3)
    (hi : rowRank a i = 2) (sub : rowKernel a i ≤ W) :
    finrank K (rowImage a i W) ≤ 1 := by
  let T := (a.V i).vecMulLinear.domRestrict W
  have le : rowKernel a i ≤ T.ker.map W.subtype := fun x hx => ⟨⟨x,sub hx⟩,hx,rfl⟩
  have low := Submodule.finrank_mono le
  rw [Submodule.finrank_map_subtype_eq] at low
  have ht := T.finrank_range_add_finrank_ker
  rw [dw] at ht
  have d := kernel_eq a i
  rw [rowImage,← LinearMap.range_domRestrict]
  change finrank K T.range ≤ 1
  omega

include hr small in
theorem outside (W : Submodule K (V K)) (dw : finrank K W = 3) :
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
theorem many_two : 26 ≤ {i | rowRank a i = 2}.ncard := by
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
  change 26 ≤ G.ncard
  omega

include hr in
theorem same_kernel [Infinite K] (hn : a.toCoefficients.NonzeroTerms)
    (W : Submodule K (V K)) (dw : finrank K W = 2) :
    {i | rowKernel a i = W}.ncard ≤ 6 := by
  have nz : a.rotate.toCoefficients.NonzeroTerms := fun i =>
    ⟨(hn i).2.1,(hn i).2.2,(hn i).1⟩
  have dc : finrank K (coordinateOrthogonal W) = 2 := by
    rw [finrank_coordinateOrthogonal,dw,Fintype.card_fin]
  apply Square39.plane_count a.rotate nz hr.le _ _ dc
  intro i hi
  apply (mem_matricesInto _ _).mpr
  rintro _ ⟨x,rfl⟩
  intro y hy
  have m : y ∈ rowKernel a i := (show rowKernel a i = W from hi).ge hy
  change y ⬝ᵥ (x ᵥ* (a.V i).transpose) = 0
  rw [vecMul_transpose,dotProduct_mulVec,show y ᵥ* a.V i = 0 from m,zero_dotProduct]

end
end Moving39
