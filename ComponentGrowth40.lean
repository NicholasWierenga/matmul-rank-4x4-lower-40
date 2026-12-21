module

public import ConstantSix39
public import MMRank.ConnectivityCost

@[expose] public section

/-! A saturation lemma. A three-dimensional subspace acting without
zero divisors already costs two dimensions on each nonempty summand.
At cost at most two there is a single active component, so the whole
conductor is killed by one multiplier from the four-dimensional space. -/
namespace Length39.Small
open Module MMRank
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (M N L : Submodule K (I → K))
variable (sub : L ≤ M) (dim : finrank K L = 3)
  (nz : ∀ m ∈ L, ∀ x ∈ conductor N M, m*x = 0 → m = 0 ∨ x = 0)

include sub dim nz in
theorem section_growth (G : Set I) (live : coordinateSection K (conductor N M) G ≠ ⊥) :
    finrank K (coordinateSection K (conductor N M) G) + 2 ≤
      finrank K (coordinateSection K (M * conductor N M) G) := by
  let D := coordinateSection K (conductor N M) G
  have h : L * D ≤ coordinateSection K (M * conductor N M) G := by
    apply Submodule.mul_le.mpr
    intro x hx y hy
    obtain ⟨hy',hz⟩ := mem_coordinateSection.mp hy
    refine mem_coordinateSection.mpr ⟨Submodule.mul_mem_mul (sub hx) hy',?_⟩
    intro i hi
    rw [Pi.mul_apply,hz i hi,mul_zero]
  have hg := coordinate_product_growth_of_noZeroDivisors L D
    (Submodule.one_le_finrank_iff.mp (by omega)) live
    (fun m hm x hx => nz m hm x (mem_coordinateSection.mp hx).1)
  have := Submodule.finrank_mono h
  change finrank K D + 2 ≤ _
  omega

include sub dim nz in
theorem small_growth (one : (1 : I → K) ∈ M) (four : finrank K M = 4)
    (cost : finrank K (M * conductor N M) ≤ finrank K (conductor N M) + 2) :
    ∃ m ∈ M, m ≠ 0 ∧ ∀ x ∈ conductor N M, m * x = 0 := by
  let D := conductor N M
  let E := M * D
  by_cases dn : D = ⊥
  · obtain ⟨m,hm,mn⟩ := M.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
    refine ⟨m,hm,mn,?_⟩
    intro x hx
    change x ∈ D at hx
    rw [dn,Submodule.mem_bot] at hx
    rw [hx,mul_zero]
  obtain ⟨x,hx,xn⟩ := D.ne_bot_iff.mp dn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp xn
  let G := coordinateComponent E i
  have es : ∀ y ∈ E, coordinateProjection K G y ∈ E := coordinateComponent_stable E i
  have ds : ∀ y ∈ D, coordinateProjection K G y ∈ D :=
    (saturated_coordinateProjection_stable_iff M N G).mpr es
  have live : coordinateSection K D G ≠ ⊥ := by
    apply (Submodule.ne_bot_iff _).mpr
    refine ⟨coordinateProjection K G x,mem_coordinateSection.mpr ⟨ds x hx,?_⟩,?_⟩
    · intro j hj
      simp [hj]
    · intro z
      have h := congrFun z i
      rw [coordinateProjection_apply,Set.indicator_of_mem (mem_coordinateComponent_self E i)] at h
      exact hi h
  have first := section_growth M N L sub dim nz G live
  have no : coordinateSection K D Gᶜ = ⊥ := by
    by_contra other
    have second := section_growth M N L sub dim nz Gᶜ other
    have split := finrank_coordinateSection_add_compl E G es
    have split' := finrank_coordinateSection_add_compl D G ds
    unfold E D at split
    unfold D at split'
    omega
  have inside : D ≤ coordinateSection K D G := by
    have split := coordinateSection_sup_compl D G ds (coordinateProjection_compl_stable D G ds)
    rw [no,sup_bot_eq] at split
    exact split.ge
  have cap := saturated_component_restriction_finrank_le M N one i
  change finrank K (coordinateRestriction M G).range ≤ _ at cap
  have ker : (coordinateRestriction M G).ker ≠ ⊥ := by
    intro e
    have sz := (coordinateRestriction M G).finrank_range_add_finrank_ker
    rw [e,finrank_bot] at sz
    omega
  obtain ⟨m,hm,mn⟩ := Submodule.ne_bot_iff _ |>.mp ker
  refine ⟨m.val,m.property,fun h => mn (Subtype.ext h),?_⟩
  intro y hy
  funext j
  rw [Pi.mul_apply,Pi.zero_apply]
  by_cases hj : j ∈ G
  · rw [show m.val j = 0 from congrFun (LinearMap.mem_ker.mp hm) ⟨j,hj⟩,zero_mul]
  rw [(mem_coordinateSection.mp (inside hy)).2 j hj,mul_zero]

end
end Length39.Small

#print axioms Length39.Small.small_growth
