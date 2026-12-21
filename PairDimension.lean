module

public import GoodPair

@[expose] public section

/-! The two-column multiplier space is eight-dimensional, as
is the space of second words vanishing on the column plane. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
variable {θ : V K}

namespace Admissible
variable (ok : Admissible a η θ)
include ok

theorem source_dim (prep : Prepared a η) : finrank K (pairSource a η θ).range = 8 := by
  obtain ⟨x,hx,xe⟩ := unit_separate θ η ok.1
  have inj : Function.Injective (pairSource a η θ) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u,v⟩ h
    change a.toCoefficients.alpha (vecMulVec η u) + a.toCoefficients.alpha (vecMulVec θ v) = 0 at h
    rw [← map_add] at h
    have eq := a.alpha_injective (h.trans (map_zero _).symm)
    have zero := congrArg (fun B => x ᵥ* B) eq
    simp only [vecMul_add,vecMul_vecMulVec,hx,xe,one_smul,zero_smul,zero_add,vecMul_zero] at zero
    rw [zero,vecMulVec_zero,add_zero] at eq
    exact Prod.ext (((outerProduct_eq_zero_iff _ _).mp eq).resolve_left prep.hη) zero
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_prod]
  simp [V]

theorem target_dim (prep : Prepared a η) : finrank K (pairTarget a η θ) ≤ 8 := by
  obtain ⟨x,hx,xe⟩ := unit_separate θ η ok.1
  have strict : pairRows η θ < coordinateHyperplane η := by
    apply lt_of_le_not_ge inf_le_left
    intro back
    have h : θ ⬝ᵥ x = 0 := (back ((dotProduct_comm η x).trans xe)).2
    exact zero_ne_one (h.symm.trans ((dotProduct_comm _ _).trans hx))
  have lo := Submodule.finrank_lt_finrank_of_lt strict
  have h := hyper_dim η prep.hη
  rw [pairTarget,a.finrank_betaInto,Fintype.card_fin]
  omega

theorem one_word [IsAlgClosed K] (prep : Prepared a η) (Y : Submodule K (I → K))
    (included : (pairSource a η θ).range * Y ≤ pairTarget a η θ) : finrank K Y ≤ 1 := by
  let M := (pairSource a η θ).range
  have dim : finrank K M = 8 := ok.source_dim prep
  obtain ⟨p,hp⟩ := unit_row prep
  have one : (1 : I → K) ∈ M := by
    refine ⟨(p,0),?_⟩
    change words a η p + words a θ 0 = 1
    rw [map_zero,add_zero,hp]
  have sub : Y ≤ pairTarget a η θ := (le_mul_of_one_mem M Y one).trans included
  by_cases empty : Y = ⊥
  · rw [empty,finrank_bot];decide
  have low := coordinate_product_growth_of_noZeroDivisors M Y
    (Submodule.one_le_finrank_iff.mp (by omega)) empty
    (fun m hm y hy => ok.nz prep m hm y (sub hy))
  have cap : finrank K (M*Y) ≤ 8 := (Submodule.finrank_mono included).trans (ok.target_dim prep)
  omega

end Admissible
end
end Length39
