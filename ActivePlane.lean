module

public import RankOneImage

@[expose] public section

/-! Any two independent joint symmetrizers evaluate independently
at some row when there is no common blocked line. -/
namespace Square39
open MMRank Module Projection44 Rank344 Rank38
noncomputable section
variable {K X U S F Z : Type*} [Field K]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup S] [Module K S] [FiniteDimensional K S]
  [AddCommGroup F] [Module K F] [AddCommGroup Z] [Module K Z]
variable (B : Z →ₗ[K] U →ₗ[K] S →ₗ[K] F) (M : U →ₗ[K] X →ₗ[K] S)

variable (joint : ∀ x, M.flip x ∈ jointSymmetrizer B)
variable (inj : Function.Injective M.flip)
variable (free : ∀ L : Submodule K S, finrank K L = 1 → ¬∀ u, L ≤ blocked B u)

include joint inj free

omit [FiniteDimensional K U] in
theorem wide_on (A : Submodule K X) (dim : finrank K A = 2) :
    ∃ u : U, 2 ≤ finrank K ((M u).domRestrict A).range := by
  let T : U →ₗ[K] A →ₗ[K] S :=
    { toFun := fun v => (M v).domRestrict A
      map_add' := by intros;rw [map_add];rfl
      map_smul' := by intros;rw [map_smul];rfl }
  have nt (x : A) (h : ∀ u, T u x = 0) : x = 0 := by
    apply Subtype.ext
    apply inj
    rw [Submodule.coe_zero,map_zero]
    exact LinearMap.ext h
  by_contra! low
  obtain ⟨L,dl,le⟩ := rank_one_image T dim.ge (fun u => Nat.le_of_lt_succ (low u)) nt
  apply free L dl
  intro u
  have h := Submodule.finrank_mono (le u)
  have dy := (T u).finrank_range_add_finrank_ker
  have nz : (T u).ker ≠ ⊥ := by
    intro e
    rw [e,finrank_bot] at dy
    omega
  obtain ⟨x,hx,xn⟩ := (T u).ker.ne_bot_iff.mp nz
  have sub : (M.flip x.val).range ≤ L := by
    rintro _ ⟨v,rfl⟩
    exact le v ⟨x,rfl⟩
  have pos : (M.flip x.val).range ≠ ⊥ := fun he =>
    xn (Subtype.ext (inj ((LinearMap.range_eq_bot.mp he).trans (map_zero _).symm)))
  have eq := Submodule.eq_of_le_of_finrank_le sub
    (by rw [dl];exact Submodule.one_le_finrank_iff.mpr pos)
  rw [← eq]
  exact range_blocked (joint x.val) (show M u x.val = 0 from hx)

omit [FiniteDimensional K U] in
theorem constant_range [Infinite K] (dx : finrank K X ≤ 4)
    (ker : ∀ u : U, u ≠ 0 → finrank K (M u).ker = 2) (w : U) (wn : w ≠ 0) :
    finrank K (M w).range = 2 ∧ ∀ u, u ≠ 0 → (M u).range = (M w).range := by
  let A := (M w).ker
  obtain ⟨v,hv⟩ := wide_on B M joint inj free A (ker w wn)
  have vn : v ≠ 0 := by
    intro h
    have eq : (M v).domRestrict A = 0 := by rw [h,map_zero];rfl
    rw [eq,LinearMap.range_zero,finrank_bot] at hv
    omega
  have high : 2 ≤ finrank K (M v).range := hv.trans
    (Submodule.finrank_mono (by rintro _ ⟨x,rfl⟩;exact ⟨x.val,rfl⟩))
  have sm (u : U) : finrank K (M u).range ≤ 2 := by
    by_cases h : u = 0
    · rw [h,map_zero,LinearMap.range_zero,finrank_bot];decide
    have d := (M u).finrank_range_add_finrank_ker
    rw [ker u h] at d
    omega
  have size (u : U) (un : u ≠ 0) : finrank K (M u).range = 2 := by
    have d := (M u).finrank_range_add_finrank_ker
    have e := (M v).finrank_range_add_finrank_ker
    rw [ker u un] at d
    rw [ker v vn] at e
    omega
  refine ⟨size w wn,?_⟩
  have step (t : U) (large : 2 ≤ finrank K ((M t).domRestrict A).range) :
      (M t).range ≤ (M w).range := by
    let Y := ((M t).domRestrict A).range
    have le : Y ≤ (M (w+t)).range := by
      rintro _ ⟨x,rfl⟩
      exact ⟨x.val,by rw [map_add,LinearMap.add_apply,show M w x.val = 0 from x.property,zero_add];rfl⟩
    have eq := Submodule.eq_of_le_of_finrank_le le ((sm _).trans large)
    have h : (M w).range ≤ (M t).range := by
      rintro _ ⟨x,rfl⟩
      have sub : Y ≤ (M t).range := by rintro _ ⟨s,rfl⟩;exact ⟨s.val,rfl⟩
      have e : M w x = M (w+t) x - M t x := by
        rw [map_add,LinearMap.add_apply,add_sub_cancel_right]
      rw [e]
      exact Submodule.sub_mem _ (sub (eq.ge ⟨_,rfl⟩)) ⟨_,rfl⟩
    exact (Submodule.eq_of_le_of_finrank_le h ((sm _).trans_eq (size w wn).symm)).ge
  intro u un
  obtain ⟨c,hc⟩ := (finite_drop ((M v).domRestrict A) ((M u).domRestrict A)).exists_notMem
  have le : 2 ≤ finrank K ((M (u-c • v)).domRestrict A).range := by
    rw [map_sub,map_smul]
    exact hv.trans (le_of_not_gt hc)
  have sub : (M u).range ≤ (M w).range := by
    rintro _ ⟨x,rfl⟩
    have e : M u x = M (u-c • v) x + c • M v x := by
      rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,sub_add_cancel]
    rw [e]
    exact Submodule.add_mem _ (step _ le ⟨_,rfl⟩) (Submodule.smul_mem _ _ (step v hv ⟨_,rfl⟩))
  exact Submodule.eq_of_le_of_finrank_le sub (by rw [size _ wn,size _ un])

end
end Square39
