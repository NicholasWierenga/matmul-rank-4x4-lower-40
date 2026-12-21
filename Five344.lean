module

public import Pencil344
public import Overlap344

@[expose] public section

/-! In the high second-conductor case there are either four or
five column directions, and the diagonal summand in the dual span
has zero intersection with the column readings. -/
namespace Rect33
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [IsAlgClosed K]
variable {a : Rect K I} {η : V K} (hr : Fintype.card I = 32) (n : Normal a η)
  (z : 7 ≤ finrank K (Z a η))

local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _

include hr n
omit [IsAlgClosed K] in
theorem dual_budget :
    3 * finrank K (planeValues a η) + 4 ≤ 20 +
      finrank K ((probes a η).range ⊓ (diagonal K).range : Submodule K (Double K)) ∧
    finrank K (planeValues a η) ≤ 6 := by
  let U := (probes a η).range
  let W := (diagonal K).range
  have sub : U ⊔ W ≤ (dualTest a η).range := by
    apply sup_le probes_sub
    rintro _ ⟨s,rfl⟩
    exact diagonal_mem n.nonzero s
  have high := (Submodule.finrank_mono sub).trans (dual_upper n.nonzero hr)
  have dw : finrank K W = 4 := by
    unfold W
    rw [LinearMap.finrank_range_of_inj diagonal_inj]
    simp [V]
  have du : finrank K U = 3 * finrank K (planeValues a η) := probe_size
  have h := Submodule.finrank_sup_add_finrank_inf_eq (K:=K) (V:=Double K) U W
  rw [dw,du] at h
  have low := (Submodule.finrank_mono (show U ≤ U ⊔ W from le_sup_left)).trans high
  rw [du] at low
  change _ ≤ 20 + finrank K (U ⊓ W : Submodule K (Double K)) ∧ _
  omega

include z
omit hr [IsAlgClosed K] in
theorem cap_read : ∀ v, v ≠ 0 → finrank K (normalizedRead a η v).ker ≤ 1 := by
  intro v vn
  have eq : (normalizedRead a η v).ker = (response a η v).ker := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  rw [eq,response_kernel]
  have hf : finrank K (coordinateHyperplane η) = 3 := by
    have := hyper_dim η n.nonzero
    omega
  exact capacity _ (a.secondConductorIntoFamily_nz η n.nonzero n.one n.nz)
    (show finrank K (V K) = 4 by simp [V]) hf z v vn

omit [IsAlgClosed K] in
theorem overlap_pre :
    finrank K ((probes a η).range.comap (diagonal K)) ≤ 1 := by
  let U := (probes a η).range.comap (diagonal K)
  by_cases h : U = ⊥
  · change finrank K U ≤ 1
    rw [h,finrank_bot]
    decide
  obtain ⟨s,hs,sn⟩ := U.ne_bot_iff.mp h
  have sub : U ≤ Submodule.span K {s} := by
    intro t ht
    obtain ⟨f,hf⟩ := hs
    obtain ⟨g,hg⟩ := ht
    by_contra out
    exact two_diagonals (normalizedRead a η) (cap_read n z) f g s t
      (fun u x => DFunLike.congr_fun (DFunLike.congr_fun hf u) x)
      (fun u x => DFunLike.congr_fun (DFunLike.congr_fun hg u) x)
      sn out (dual_budget hr n).2
  exact (Submodule.finrank_mono sub).trans_eq (finrank_span_singleton sn)

omit [IsAlgClosed K] in
theorem overlap_small :
    finrank K ((probes a η).range ⊓ (diagonal K).range : Submodule K (Double K)) ≤ 1 := by
  rw [inf_comm,← Submodule.map_comap_eq]
  exact (Submodule.finrank_map_le _ _).trans (overlap_pre hr n z)

theorem high_span :
    4 ≤ finrank K (planeValues a η) ∧ finrank K (planeValues a η) ≤ 5 ∧
      (probes a η).range ⊓ (diagonal K).range = ⊥ := by
  have hc := cap_read n z
  have low : 4 ≤ finrank K (planeValues a η) :=
    (show finrank K (V K) = 4 by simp [V]).ge.trans
      (min_range (normalizedRead a η) hc (Or.inr (by simp [V])))
  have l := (dual_budget hr n).1.trans (Nat.add_le_add_left (overlap_small hr n z) 20)
  have high : finrank K (planeValues a η) ≤ 5 := by omega
  refine ⟨low,high,?_⟩
  apply eq_bot_iff.mpr
  rintro _ ⟨⟨f,hf⟩,⟨s,rfl⟩⟩
  by_cases sn : s = 0
  · rw [sn,map_zero];exact Submodule.zero_mem _
  have bad := restrict_cap (normalizedRead a η) hc f s
    (fun u x => DFunLike.congr_fun (DFunLike.congr_fun hf u) x) sn
  omega

end
end Rect33

#print axioms Rect33.high_span






