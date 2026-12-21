module

public import YGap

@[expose] public section

/-! If the second dimension is at most three and the symmetric
families do not vanish on a plane, only the 5 by 6 case survives. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

variable (η : V K) (J : Chart K) (R : Test K) (f : V K)
variable [IsAlgClosed K]
variable (rd : Rank38.Ready a η J R f) (hr : Fintype.card I = 38)
include rd hr

omit [IsAlgClosed K] in
theorem extra_budget :
    finrank K (restricted a η J) + finrank K (D3 a η J) ≤
      34 + finrank K (Rank344.D a η) := by
  have fr := rd.core
  obtain ⟨m,hm,hspan⟩ := fourth a η J fr.hη (rows_inj J R fr.hR)
  have ht := finrank_range_add_le_of_injective (tests a η J) (enlarged a η J m).range.subtype
    (enlarged a η J m).range.subtype_injective
  rw [tests_range,Module.finrank_fintype_fun_eq_card] at ht
  have hi := enlarged_cap a η J fr.hη m hm
  have size := enlarged_size a η J m hspan
  omega

theorem if_maximal (hd : finrank K (Rank344.D a η) = 3) :
    finrank K (Rank344.E a η) = 6 := by
  have fr := rd.core
  have he := (size_bound a η J rd.nonzero R fr hr).1
  have hm : finrank K (Rank344.M a η) = 4 := by
    have hF : finrank K (coordinateHyperplane η) = 3 := by
      have h := hyper_dim η fr.hη
      omega
    rw [Rank344.M,a.finrank_alphaOn,hF,Fintype.card_fin]
  have growth := coordinate_product_growth_of_noZeroDivisors (Rank344.M a η) (Rank344.D a η)
    (Submodule.one_le_finrank_iff.mp (by omega)) (Submodule.one_le_finrank_iff.mp (by omega))
    (full_nozero38 a rd.nonzero η fr.hη (M_sub a η J fr.h1) fr.hgen hr.le)
  unfold Rank344.E at *
  omega

theorem six_required (hd : 5 ≤ finrank K (D3 a η J)) (loss : no_plane a η J) :
    finrank K (projected a η J) = 6 := by
  obtain ⟨_,star,cap⟩ := size_bound a η J rd.nonzero R rd.core hr
  have budget := extra_budget a η J R f rd hr
  by_contra h
  have b5 : finrank K (projected a η J) ≤ 5 := by omega
  have bad (u : P3 K) (hu : u ≠ 0) : 2 ≤ finrank K (Rank38.evalH a η J u).ker := by
    by_contra! hk
    have low := rank_gap a η J rd.core.hη loss rd.core.h1 (by omega) u hu (by omega)
    omega
  obtain ⟨u,hu,le⟩ := Rank38.vanish_two a η J R rd.core b5
  have need := bad u hu
  have d3 : finrank K (Rank344.D a η) = 3 := by omega
  have e6 := if_maximal a η J R f rd hr d3
  obtain ⟨x,hx,onto⟩ := row_surjective a η J R f rd hr d3 e6
  have hk := bad x hx
  have size := (Rank38.evalH a η J x).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,show finrank K (V K) = 4 by simp [V]] at size
  have low := size.le.trans b5
  omega

theorem small_dimensions (hz : finrank K (Z3 a η J) ≤ 3) (loss : no_plane a η J) :
    finrank K (Z3 a η J) = 3 ∧ finrank K (D3 a η J) = 5 ∧
    finrank K (projected a η J) = 6 ∧ finrank K (restricted a η J) = 32 ∧
    finrank K (Rank344.D a η) = 3 ∧ finrank K (Rank344.E a η) = 6 ∧
    ∀ u : P3 K, u ≠ 0 → Function.Surjective (Rank38.evalH a η J u) := by
  have fr := rd.core
  have dz := (budget a η J fr.hη (rows_inj J R fr.hR) fr.h1 fr.hnz).1
  obtain ⟨_,star,cap⟩ := size_bound a η J rd.nonzero R fr hr
  have hb := six_required a η J R f rd hr (by omega) loss
  have low := projected_strict a η J fr.hη fr.hreg R fr.hR fr.hnz
  have high := extra_budget a η J R f rd hr
  have d3 : finrank K (Rank344.D a η) = 3 := by omega
  refine ⟨by omega,by omega,hb,by omega,d3,if_maximal _ _ _ _ _ rd hr d3,?_⟩
  intro u hu
  have kr := Rank38.row_cap a η J R fr u hu
  have size := (Rank38.evalH a η J u).finrank_range_add_finrank_ker
  rw [hb] at size
  have le := (Rank38.evalH a η J u).range.finrank_le
  have dim : finrank K (V K) = 4 := by simp [V]
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [dim] at le ⊢
  omega

end
end Square39
