module

public import StarProjection

@[expose] public section

/-! If every nonzero projected reciprocal family has rank at least two,
a row with at most a one-dimensional evaluation kernel gives a strict
dimension gap by the rank-one commutator argument. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

open Rank38
variable (η : V K) (J : Chart K)

def no_plane : Prop := ∀ d : D3 a η J, d ≠ 0 → 2 ≤ finrank K (Y a η J d).range

variable (hη : η ≠ 0) (loss : no_plane a η J)
include hη loss

theorem rank_injective (u : P3 K) (hs : finrank K (evalH a η J u).ker ≤ 1) :
    Function.Injective ((Y a η J).flip u) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro d hd
  by_contra h
  have sub : (Y a η J d).range ≤ (evalH a η J u).ker := by
    rintro _ ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    change Y a η J d u = 0 at hd
    rw [symY a η J hη,hd,map_zero]
  have low := loss d h
  exact (by decide : ¬ (2 : ℕ) ≤ 1) (low.trans ((Submodule.finrank_mono sub).trans hs))

variable [IsAlgClosed K] (one : (1 : I → K) ∈ M3 a η J)
include one
theorem rank_gap (hd : 0 < finrank K (D3 a η J)) (u : P3 K) (hu : u ≠ 0)
    (hs : finrank K (evalH a η J u).ker ≤ 1) :
    finrank K (D3 a η J) < finrank K (projected a η J) := by
  let _ : Nontrivial (D3 a η J) := Module.nontrivial_of_finrank_pos hd
  have inj := rank_injective a η J hη loss u hs
  apply lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective inj)
  intro eq
  let E := LinearEquiv.ofInjectiveOfFinrankEq _ inj eq
  let T (v : P3 K) : End K (D3 a η J) := E.symm.toLinearMap.comp ((Y a η J).flip v)
  have te (v : P3 K) (d : D3 a η J) : E (T v d) = Y a η J d v :=
    E.apply_symm_apply _
  have sy (v : P3 K) (d : D3 a η J) :
      evalH a η J u (E (T v d)) = evalH a η J v (E d) := by
    rw [te,symY a η J hη]
    rfl
  let L := (evalH a η J u).ker.comap E.toLinearMap
  have hL : finrank K L ≤ 1 := by
    have h := Submodule.finrank_mono (Submodule.map_comap_le E.toLinearMap (evalH a η J u).ker)
    exact (E.finrank_map_eq L).symm.le.trans (h.trans hs)
  have hc (v w : P3 K) (d : D3 a η J) : T v (T w d) - T w (T v d) ∈ L := by
    change evalH a η J u (E (T v (T w d) - T w (T v d))) = 0
    rw [map_sub,map_sub,sy,sy,te,te,symY a η J hη d w v,sub_self]
  have hle : ¬ (⊤ : Submodule K (P3 K)) ≤ Submodule.span K {u} := fun h => by
    have h' := Submodule.finrank_mono h
    simp [P3,finrank_span_singleton hu] at h'
  obtain ⟨v,_,hout⟩ := Set.not_subset.mp hle
  have iv : Independent u v := ⟨hu,hout⟩
  obtain ⟨w,sl⟩ := slice_exists a η J u v one iv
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
  have bad := (loss d hd0).trans (Submodule.finrank_mono sub)
  rw [finrank_span_singleton (show E d ≠ 0 from fun he => hd0 (E.injective (he.trans (map_zero E).symm)))] at bad
  omega


end
end Square39
