module

public import Multiplicity38

@[expose] public section

/-! A small second conductor forces every projected plane to
have product dimension at least fifteen. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)
open Rank38
variable (η : V K) (J : Chart K) (u v t : P3 K)

theorem plane_estimate38 (h : Slice a η J u v t) (R : Test K) (fr : Frame a η J R)
    (hr : Fintype.card I = 38) (hz : finrank K (Z3 a η J) ≤ 3) :
    27 ≤ finrank K (A2 a η J u v) + finrank K (D2 a η J u v) := by
  have ho : M3 a η J * B0 a η ≤ coordinateOrthogonal a.toCoefficients.gamma.range := by
    apply le_trans _ (a.restricted_product_le_orthogonal (coordinateHyperplane η))
    rw [mul_comm,mul_le_iff_le_conductor]
    exact (M_sub a η J).trans ((mul_le_iff_le_conductor _ _ _).mp (by rw [mul_comm]))
  have he := two_direction a.toCoefficients.gamma.range (B0 a η)
    (word a η J t) (word a η J u) (word a η J v) h.unit
    (by rw [slice_span a η J u v t h]; exact ho)
  have hb : finrank K (B0 a η) = 12 := by
    have hf : finrank K (coordinateHyperplane η) = 3 := by
      have hd := hyper_dim η fr.hη
      omega
    rw [B0,a.finrank_betaInto,hf,Fintype.card_fin]
  rw [slice_span a η J u v t h,a.finrank_range_gamma,Fintype.card_fin,hb,hr] at he
  change 2 * (4*4) + 3 * 12 ≤ 38 + finrank K (A2 a η J u v) +
    finrank K (D2 a η J u v) + finrank K (Z3 a η J) at he
  omega

theorem too_small [IsAlgClosed K] (R : Test K) (f : V K) (rd : Ready a η J R f)
    (hr : Fintype.card I = 38) (hz : finrank K (Z3 a η J) ≤ 3) (ind : Independent u v)
    (ha : finrank K (A2 a η J u v) ≤ 14) :
    False := by
  obtain ⟨t,h⟩ := slice_exists a η J u v rd.core.h1 ind
  have lo := plane_estimate38 a η J u v t h R rd.core hr hz
  have hk := plane_missing38 a η J R f rd hr _ (omitted_same a η J u v t h rd.core.h1)
  have reg : NoPairZero (rowPairs a η J u v) := pair_regular a η J u v R rd.core ind ha
  have cap := pair_dim _ reg
  have hnot : v ᵥ* J ∉ Submodule.span K {u ᵥ* J} := by
    intro he
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp he
    apply ind.out
    apply Submodule.mem_span_singleton.mpr
    exact ⟨c,rows_inj J R rd.core.hR (by rw [map_smul]; exact hc)⟩
  have upper := skew_bound _ reg (u ᵥ* J) (v ᵥ* J) hnot
  have sub := image_sub a η J u v rd.core.hη
  have le := Submodule.finrank_mono sub
  have loss := rows_ker a η J u v
  have dim := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(D2 a η J u v))
    (V₂ := V K →ₗ[K] rowPairs a η J u v) (bothRows a η J u v)
  omega

end
end Square39
