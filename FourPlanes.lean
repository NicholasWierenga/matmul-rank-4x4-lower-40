module

public import PlaneStrict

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

theorem plane_estimate4 (h : Slice a η J u v t) (R : Test K) (fr : Frame a η J R)
    (hr : Fintype.card I = 38) (hz : finrank K (Z3 a η J) ≤ 4) :
    26 ≤ finrank K (A2 a η J u v) + finrank K (D2 a η J u v) := by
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

theorem too_small4 [IsAlgClosed K] (R : Test K) (f : V K) (rd : Ready a η J R f)
    (hr : Fintype.card I = 38) (hz : finrank K (Z3 a η J) ≤ 4) (ind : Independent u v)
    (ha : finrank K (A2 a η J u v) ≤ 14) :
    False := by
  obtain ⟨t,h⟩ := slice_exists a η J u v rd.core.h1 ind
  have lo := plane_estimate4 a η J u v t h R rd.core hr hz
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
  have strict : finrank K (bothRows a η J u v).range ≤ 8 := by
    by_contra! hlarge
    have hd : finrank K (skew (rowPairs a η J u v) (u ᵥ* J) (v ᵥ* J)).ker ≤
        finrank K (bothRows a η J u v).range := by omega
    have he := Submodule.eq_of_le_of_finrank_le (K := K)
      (V := V K →ₗ[K] rowPairs a η J u v) sub hd
    have empty := if_full a η J u v R f rd reg (by omega) he
    rw [empty,Set.ncard_empty] at loss
    omega
  omega

variable (d : D3 a η J)
theorem plane_equality4 [IsAlgClosed K] (R : Test K) (f : V K) (rd : Ready a η J R f)
    (hr : Fintype.card I = 38) (hz : finrank K (Z3 a η J) ≤ 4) (hd : d ≠ 0)
    (u v : P3 K) (ind : Independent u v) (hu : raw a η J d u = 0)
    (hv : raw a η J d v = 0) :
    finrank K (A2 a η J u v) = 15 ∧ omitted a η J u v = ∅ := by
  classical
  have hdim := extra_dim38 a η J d R f rd hr hd u ind.nx hu
  have ho := extra_orth a η J d u v hu hv
  have hsup := Submodule.finrank_mono ho
  rw [finrank_coordinateOrthogonal,hr] at hsup
  have hle := intersection_bound a η J d rd.core.hη
  have hk := (Submodule.finrank_map_le a.toCoefficients.gamma (projectedFiber a η J d)).trans
    (fiber_bound a η J d R rd.core.hR u v ind hu hv)
  have hlo := Submodule.finrank_mono hle
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (extraTest a η J d).range
    a.toCoefficients.gamma.range
  rw [a.finrank_range_gamma,Fintype.card_fin,hdim] at hs
  change finrank K (sumSpace a η J d) +
    finrank K ↥((extraTest a η J d).range ⊓ a.toCoefficients.gamma.range :
      Submodule K (I → K)) = 12+4*4 at hs
  have eq : finrank K (A2 a η J u v) = 15 := by
    have lim : ¬ finrank K (A2 a η J u v) ≤ 14 := too_small4 a η J u v R f rd hr hz ind
    omega
  refine ⟨eq,?_⟩
  have eq1 : sumSpace a η J d = coordinateOrthogonal (A2 a η J u v) := by
    apply Submodule.eq_of_le_of_finrank_le ho
    rw [finrank_coordinateOrthogonal,hr]
    omega
  have eq2 : (extraTest a η J d).range ⊓ a.toCoefficients.gamma.range =
      (projectedFiber a η J d).map a.toCoefficients.gamma := by
    apply Submodule.eq_of_le_of_finrank_le hle
    omega
  have fiber : (projectedFiber a η J d).map a.toCoefficients.gamma ≤
      (extraTest a η J d).range := eq2.symm.le.trans inf_le_left
  apply Set.eq_empty_of_forall_notMem
  intro i hi
  have mem : Pi.single i 1 ∈ sumSpace a η J d := by
    rw [eq1]
    have sub : A2 a η J u v ≤ (LinearMap.proj i : (I → K) →ₗ[K] K).ker := by
      apply Submodule.mul_le.mpr
      intro x hx y _
      have hl : M2 a η J u v ≤ (LinearMap.proj i : (I → K) →ₗ[K] K).ker := by
        apply Submodule.span_le.mpr
        intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl|h
        · exact hi.1
        · rw [Set.mem_singleton_iff.mp h]; exact hi.2
      change x i * y i = 0
      rw [show x i = 0 from hl hx,zero_mul]
    intro y hy
    change y ⬝ᵥ (Pi.single i 1) = 0
    rw [dotProduct_single,mul_one]
    exact sub hy
  obtain ⟨_,⟨A,rfl⟩,_,⟨C,rfl⟩,he⟩ := Submodule.mem_sup.mp mem
  have hc := unit_fiber a η J d rd.core.hη rd.core.hreg u ind.nx hu rd.core.h1 i A C he
  apply no_unit a η J d f rd.hf rd.hw fiber i
  rw [← he]
  exact Submodule.add_mem _ ⟨A,rfl⟩ (fiber ⟨C,hc,rfl⟩)

variable (R : Test K) (f : V K) [IsAlgClosed K]
variable (rd : Ready a η J R f) (hr : Fintype.card I = 38)
include rd hr

theorem no_plane_four (hz : finrank K (Z3 a η J) ≤ 4) : no_plane a η J := by
  intro d hd
  by_contra! h
  have hdim := (Y a η J d).finrank_range_add_finrank_ker
  rw [show finrank K (P3 K) = 3 by simp [P3]] at hdim
  obtain ⟨u,hu,v,hv,ind⟩ := independent_in _ (by omega : 2 ≤ finrank K (Y a η J d).ker)
  have hu := congrArg Subtype.val (LinearMap.mem_ker.mp hu)
  have hv := congrArg Subtype.val (LinearMap.mem_ker.mp hv)
  obtain ⟨eq,om⟩ := plane_equality4 _ _ _ _ _ _ rd hr hz hd u v ind hu hv
  obtain ⟨t,sl⟩ := slice_exists a η J u v rd.core.h1 ind
  have lo := plane_estimate4 a η J u v t sl R rd.core hr hz
  have hi := plane_strict a η J u v R f rd hr ind eq.le om
  omega

end
end Square39
