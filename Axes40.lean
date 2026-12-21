module

public import ExactColumn40

@[expose] public section

/-! Three redundant column directions are exactly the diagonal directions in the normalized gap. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.DoubleColumn Length39.Projected High39.Tests
variable {θ : V K} {y : I → K}

namespace ExactChart
variable (A : ExactChart a η f)
include A

theorem price (hy : y ∈ atZ a η f) :
    finrank K (standard a η f) ≤ finrank K (Redundant a η f y) := by
  let B := (restrict f).comp (High39.Last.columns a η y)
  let U := standard a η f
  let Q := U.mkQ
  have sub : (Q.comp B).range ≤ (projectedMaps a η f).map Q := by
    rintro _ ⟨b,rfl⟩
    exact ⟨_,projected_in hy b,rfl⟩
  have eq : (Q.comp B).ker = Redundant a η f y := by
    ext b
    rw [LinearMap.mem_ker,LinearMap.comp_apply]
    exact Submodule.Quotient.mk_eq_zero _
  have sum := (Q.comp B).finrank_range_add_finrank_ker
  rw [eq,show finrank K (V K) = 4 by simp [V]] at sum
  have e := count_kernel Q (projectedMaps a η f)
  unfold Q at e
  rw [Submodule.ker_mkQ,inf_eq_right.mpr (mapped_full a η f)] at e
  exact (show ∀ a b c d e : ℕ, a+b=4 → a≤c → c+d=e → e≤4 → d≤b by omega)
    _ _ _ _ _ sum (Submodule.finrank_mono sub) e A.upper

theorem axis_eq (G : Gap a η) (hy : y ∈ atZ a η f) (out : y ∉ fullZ a η) :
    Redundant a η f y = axes G := by
  have small : finrank K (axes G) ≤ 3 := by
    have ht := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (axes_proper G A.scene))
    rw [finrank_top,show finrank K (V K) = 4 by simp [V]] at ht
    exact Nat.le_of_lt_succ ht
  exact Submodule.eq_of_le_of_finrank_le (fun _ h => A.axis G hy out h)
    (small.trans (A.three.trans (A.price hy)))

theorem size (G : Gap a η) : finrank K (axes G) = 3 ∧ finrank K (standard a η f) = 3 := by
  obtain ⟨y,hy,out⟩ := A.active
  have le := A.price hy
  rw [A.axis_eq G hy out] at le
  have small := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (axes_proper G A.scene))
  rw [finrank_top,show finrank K (V K) = 4 by simp [V]] at small
  exact (show ∀ m n : ℕ, 3 ≤ m → m≤n → n<4 → n=3 ∧ m=3 by omega) _ _ A.three le small

theorem at_axis (G : Gap a η) (hy : y ∈ atZ a η f) (ht : θ ∈ axes G) :
    ∃ F ∈ fullMaps a η, ∀ u v,
      gammaOut a (words a η u * (words a θ v * y)) = vecMulVec (F u) v := by
  apply A.full_columns hy
  by_cases base : y ∈ fullZ a η
  · exact ⟨_,full_in base θ,rfl⟩
  exact (A.axis_eq G hy base).ge ht

end ExactChart

end
end Length39.Four
