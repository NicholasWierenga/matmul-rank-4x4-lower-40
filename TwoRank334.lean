module

public import Good334

@[expose] public section

/-! No scalar translate of a nonzero multiple of a good reference
value can have rank below two. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

theorem inside_range (X : Submodule K (P K)) (A B : End3 K) (ax : A.range ≤ X)
    (k c : K) (cn : c ≠ 0) (he : B = k • A + c • LinearMap.id) :
    B.ker ≤ X := by
  intro y hy
  have eq : k • A y + c • y = 0 := by
    have e := LinearMap.mem_ker.mp hy
    rw [he] at e
    exact e
  apply (Submodule.smul_mem_iff _ cn).mp
  rw [eq_neg_of_add_eq_zero_right eq]
  exact X.neg_mem (X.smul_mem _ (ax ⟨y,rfl⟩))

theorem two_rank (X : Submodule K (P K)) (dx : finrank K X = 2) (A B : End3 K)
    (ax : A.range = X) (mv : Moves X A)
    (k c : K) (kn : k ≠ 0) (he : B = k • A + c • LinearMap.id) :
    2 ≤ finrank K B.range := by
  by_cases z : c = 0
  · rw [he,z,zero_smul,add_zero]
    have eq : (k • A).range = A.range := by
      ext y
      constructor
      · rintro ⟨x,rfl⟩
        exact A.range.smul_mem k ⟨x,rfl⟩
      rintro ⟨x,rfl⟩
      exact ⟨k⁻¹ • x,by rw [LinearMap.smul_apply,map_smul,smul_inv_smul₀ kn]⟩
    rw [eq,ax,dx]
  by_contra! bad
  have d := B.finrank_range_add_finrank_ker
  rw [show finrank K (P K) = 3 by simp [P]] at d
  have cap : finrank K X ≤ finrank K B.ker := by omega
  have eq := Submodule.eq_of_le_of_finrank_le (inside_range X A B ax.le k c z he) cap
  obtain ⟨y,hy,yn⟩ := mv
  have e : k • A y + c • y = 0 := by
    have m := LinearMap.mem_ker.mp (eq.ge hy)
    rw [he] at m
    exact m
  have h := congrArg (crossProduct y) (eq_neg_of_add_eq_zero_left e)
  rw [map_smul,map_neg,map_smul,cross_self,smul_zero,neg_zero] at h
  exact yn ((smul_eq_zero.mp h).resolve_left kn)

variable (a : Alg K I)
theorem mix_kernel (i : I) (x : P K) (D : Col K) :
    (a.U i).mulVecLin.ker ≤ (mix a i x D).ker := by
  intro y hy
  change rowMap D (a.V i) (x ⨯₃ ((a.U i).mulVecLin y)) = 0
  rw [LinearMap.mem_ker.mp hy,map_zero,map_zero]

theorem mix_first (i : I) (x : P K) (D : Col K) :
    finrank K (mix a i x D).range ≤ (a.U i).rank := by
  have lo := Submodule.finrank_mono (mix_kernel a i x D)
  have h := (mix a i x D).finrank_range_add_finrank_ker
  have u := (a.U i).mulVecLin.finrank_range_add_finrank_ker
  change finrank K (mix a i x D).range ≤ finrank K (a.U i).mulVecLin.range
  apply Nat.le_of_add_le_add_right
  exact (Nat.add_le_add_left lo _).trans (h.trans u.symm).le

end
end Rank334

#print axioms Rank334.two_rank
