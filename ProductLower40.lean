module

public import ConstantSix39

@[expose] public section

/-! Apply the two-conductor bound to the orthogonal complement of the projected product. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

variable {R : Test K}

theorem product_lower (fr : Frame a η J R) (hr : Fintype.card I = 39) :
    36 ≤ 2 * finrank K (M3 a η J * B0 a η) + finrank K (Z3 a η J) := by
  let N := coordinateOrthogonal (M3 a η J * B0 a η)
  have hm : finrank K (M3 a η J) = 3 := by
    rw [M3,LinearMap.finrank_range_of_inj (word_injective a η J fr.hη (rows_inj _ _ fr.hR))]
    simp [P3]
  have inc : B0 a η ≤ coordinateOrthogonal (M3 a η J * N) := by
    apply (le_coordinateOrthogonal_mul_iff _ _ _).mpr
    unfold N
    rw [coordinateOrthogonal_involutive]
  have sharp := two_conductor_dimension_sum_bound _ _ _ fr.h1 hm inc
  have le := Submodule.finrank_mono (conductor_le_of_one_mem N _ fr.h1)
  have hn : finrank K N = 39 - finrank K (M3 a η J * B0 a η) := by
    unfold N;rw [finrank_coordinateOrthogonal,hr]
  have hb : finrank K (B0 a η) = 12 := by
    rw [B0,a.finrank_betaInto,Fintype.card_fin,show finrank K (coordinateHyperplane η) = 3 from
      Nat.add_right_cancel (hyper_dim η fr.hη)]
  rw [hb,hr] at sharp
  unfold Z3
  omega


theorem product_sixteen (fr : Frame a η J R) (hr : Fintype.card I = 39)
    (hz : finrank K (Z3 a η J) ≤ 4) :
    16 ≤ finrank K (M3 a η J * B0 a η) := by
  have := product_lower fr hr
  omega

end
end Length39.Small

#print axioms Length39.Small.product_sixteen
