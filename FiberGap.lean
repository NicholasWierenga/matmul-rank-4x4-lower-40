module

public import FiberEval

@[expose] public section

/-! The equality case would induce two endomorphisms with commutator
of rank at most one. A common eigenvector contradicts the plane count. -/
namespace Rank38
open MMRank Module Projection44 Matrix
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [IsAlgClosed K]
variable (a : Square K I) (η : V K) (J : Chart K) (R : Test K) (f : V K)
variable (rd : Ready a η J R f) (hr : Fintype.card I = 37)
include rd hr

theorem Y_gap (hd : 0 < finrank K (D3 a η J)) (u : P3 K) (hu : u ≠ 0)
    (hs : finrank K (evalH a η J u).ker ≤ 1) :
    finrank K (D3 a η J) < finrank K (projected a η J) := by
  let _ : Nontrivial (D3 a η J) := Module.nontrivial_of_finrank_pos hd
  have inj := Y_injective a η J R f rd hr u hs
  apply lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective inj)
  intro eq
  let E := LinearEquiv.ofInjectiveOfFinrankEq _ inj eq
  let T (v : P3 K) : End K (D3 a η J) := E.symm.toLinearMap.comp ((Y a η J).flip v)
  have te (v : P3 K) (d : D3 a η J) : E (T v d) = Y a η J d v :=
    E.apply_symm_apply _
  have sy (v : P3 K) (d : D3 a η J) :
      evalH a η J u (E (T v d)) = evalH a η J v (E d) := by
    rw [te,symY a η J rd.core.hη]
    rfl
  let L := (evalH a η J u).ker.comap E.toLinearMap
  have hL : finrank K L ≤ 1 := by
    have h := Submodule.finrank_mono (Submodule.map_comap_le E.toLinearMap (evalH a η J u).ker)
    exact (E.finrank_map_eq L).symm.le.trans (h.trans hs)
  have hc (v w : P3 K) (d : D3 a η J) : T v (T w d) - T w (T v d) ∈ L := by
    change evalH a η J u (E (T v (T w d) - T w (T v d))) = 0
    rw [map_sub,map_sub,sy,sy,te,te,symY a η J rd.core.hη d w v,sub_self]
  have hle : ¬ (⊤ : Submodule K (P3 K)) ≤ Submodule.span K {u} := fun h => by
    have h' := Submodule.finrank_mono h
    simp [P3,finrank_span_singleton hu] at h'
  obtain ⟨v,_,hout⟩ := Set.not_subset.mp hle
  have iv : Independent u v := ⟨hu,hout⟩
  obtain ⟨w,sl⟩ := slice_exists a η J u v rd.core.h1 iv
  obtain ⟨d,c,e,hd0,hv,hw⟩ := eigen_rank_one (T v) (T w) L hL (hc v w)
  have sub : (Y a η J d).range ≤ Submodule.span K {E d} := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨p,q,t,rfl⟩ := sl.all x
    rw [map_add,map_add,map_smul,map_smul,map_smul,← te v,← te w,hv,hw,map_smul,map_smul]
    change p • E d + q • c • E d + t • e • E d ∈ _
    have mem : E d ∈ Submodule.span K {E d} := Submodule.subset_span (Set.mem_singleton _)
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ mem)
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ mem)))
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ mem))
  have bad := (Y_large a η J R f rd hr d hd0).trans (Submodule.finrank_mono sub)
  rw [finrank_span_singleton (show E d ≠ 0 from fun he => hd0 (E.injective (he.trans (map_zero E).symm)))] at bad
  omega

theorem d_four (hd : 4 ≤ finrank K (D3 a η J))
    (hb : 3 * finrank K (D3 a η J) + 8 * finrank K (projected a η J) ≤ 62) :
    finrank K (D3 a η J) = 4 := by
  by_contra h
  have b5 : finrank K (projected a η J) ≤ 5 := by omega
  obtain ⟨u,hu,cap⟩ := vanish_two a η J R rd.core b5
  have s := restricted_cap a η J R f rd hr
  have gap := Y_gap a η J R f rd hr (by omega) u hu (by omega)
  omega

end
end Rank38
