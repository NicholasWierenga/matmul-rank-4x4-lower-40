module

public import EigenLabels
public import CoreZero
public import SkewSharp

@[expose] public section

/-! No plane can have product dimension at most fourteen at
projected second dimension five. At fifteen with full support, its
first conductor would violate the eigen-direction bound. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

variable (η : V K) (J : Chart K) (u v : P3 K)
theorem strict_five [IsAlgClosed K] (R : Test K) (f : V K)
    (rd : Ready a η J R f) (hr : Fintype.card I = 38)
    (ind : Independent u v) (ha : finrank K (A2 a η J u v) ≤ 15)
    (om : omitted a η J u v = ∅) : finrank K (D2 a η J u v) ≤ 9 := by
  let G := rowPairs a η J u v
  let L := bothRows a η J u v
  let x := u ᵥ* J
  let y := v ᵥ* J
  have hi := rows_inj J R rd.core.hR
  have xn : x ≠ 0 := fun h => ind.nx (hi (h.trans (map_zero _).symm))
  have out : y ∉ Submodule.span K {x} := by
    intro h
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp h
    apply ind.out
    exact Submodule.mem_span_singleton.mpr ⟨t,hi (by rw [map_smul];exact ht)⟩
  obtain ⟨s,t,wide⟩ := wide_choice _ _ _ _ _ R rd.core hr ind ha om
  obtain ⟨bound,cap⟩ := skew_dimension G x y xn out s t wide
  have sub : L.range ≤ (skew G x y).ker := image_sub _ _ _ _ _ rd.core.hη
  have le : finrank K L.range ≤ 3 * finrank K G := (Submodule.finrank_mono sub).trans cap
  have loss := rows_ker a η J u v
  rw [om,Set.ncard_empty] at loss
  change finrank K L.ker ≤ 0 at loss
  have dim := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(D2 a η J u v))
    (V₂ := V K →ₗ[K] G) L
  change finrank K L.range + finrank K L.ker = finrank K (D2 a η J u v) at dim
  by_contra! large
  have bad : ¬ NoPairZero G := fun h => by have := pair_dim G h;omega
  unfold NoPairZero at bad
  push Not at bad
  obtain ⟨p,c,d,nz,rel,pn⟩ := bad
  let w := c • u+d • v
  have wn : w ≠ 0 := ind.combo c d nz
  have un : c • x+d • y ≠ 0 := by
    have he : J.vecMulLinear w = c • x+d • y := by unfold w;rw [map_add,map_smul,map_smul];rfl
    intro h
    exact wn (hi (he.trans (h.trans (map_zero _).symm)))
  have sd : finrank K (coordinateHyperplane (c • x+d • y)) = 3 := by
    have e := hyper_dim _ un
    omega
  have low := eigen_labels a η J u v R rd.core rd.nonzero hr ind ha om p c d nz rel pn
  have h : finrank K L.range ≤ 9 := zero_intersection p _ sd L.range sub
    (skew_mem p x y c d nz rel) pn
    (fun r h => core_empty _ _ low r (simple_support a η J u v p pn c d rel r h)) (by omega)
  omega

variable (t : P3 K)
theorem plane_estimate5 (h : Slice a η J u v t) (R : Test K) (fr : Frame a η J R)
    (hr : Fintype.card I = 38) (hz : finrank K (Z3 a η J) ≤ 5) :
    25 ≤ finrank K (A2 a η J u v) + finrank K (D2 a η J u v) := by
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

theorem too_small5 [IsAlgClosed K] (R : Test K) (f : V K) (rd : Ready a η J R f)
    (hr : Fintype.card I = 38) (hz : finrank K (Z3 a η J) ≤ 5) (ind : Independent u v)
    (ha : finrank K (A2 a η J u v) ≤ 14) :
    False := by
  obtain ⟨t,h⟩ := slice_exists a η J u v rd.core.h1 ind
  have lo := plane_estimate5 a η J u v t h R rd.core hr hz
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
  have hi := rows_inj _ _ rd.core.hR
  have nx : u ᵥ* J ≠ 0 := fun h => ind.nx (hi (h.trans (map_zero _).symm))
  have sharp := skew_sharp _ reg (u ᵥ* J) (v ᵥ* J) nx hnot
  have he := Submodule.eq_of_le_of_finrank_le (K := K)
    (V := V K →ₗ[K] rowPairs a η J u v) sub (by omega)
  have empty := if_full a η J u v R f rd reg (by omega) he
  rw [empty,Set.ncard_empty] at loss
  omega

end
end Five39
