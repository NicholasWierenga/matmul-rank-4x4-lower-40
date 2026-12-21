module

public import NoCommon38
public import CollapseKernel

@[expose] public section

/-! If both conductors have at least four dimensions and no nonzero
first family vanishes on a plane, every nonzero row has a blocked plane. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

open Rank38 Rank344
variable (η : V K) (J : Chart K)

theorem at_most_two (R : Test K) (fr : Frame a η J R)
    (hz : 4 ≤ finrank K (Z3 a η J)) (u : P3 K) (hu : u ≠ 0) :
    finrank K (blocked (family a η J) u) ≤ 2 := by
  let B := family a η J
  have hnz := family_nz a η J fr.hη (rows_inj _ _ fr.hR) fr.h1 fr.hnz
  have hi : Function.Injective (B.flip u) := by
    intro x y h
    apply sub_eq_zero.mp
    have he : (B.flip u) (x-y) = 0 := by rw [map_sub,h,sub_self]
    exact (hnz _ _ he).resolve_right hu
  have he := finrank_le_annihilator_capacity (blocked B u) ⊤ (B.flip u) hi
    (fun _ => le_top) (fun z _ h => mem_blocked.mp h z)
  have hf : finrank K (coordinateHyperplane η) = 3 := by
    have h := hyper_dim η fr.hη
    omega
  rw [finrank_top,hf,show finrank K (V K) = 4 by simp [V]] at he
  change finrank K (blocked B u) ≤ 2
  omega

variable [IsAlgClosed K] (R : Test K) (f : V K) (rd : Ready a η J R f)
variable (hr : Fintype.card I = 38) (safe : safeAmple (pts a η) J)

include rd hr safe in
theorem blocked_two (hz : 4 ≤ finrank K (Z3 a η J))
    (hd : 4 ≤ finrank K (D3 a η J)) (loss : no_plane a η J)
    (u : P3 K) (hu : u ≠ 0) : finrank K (blocked (family a η J) u) = 2 := by
  have cap := at_most_two _ _ _ R rd.core hz
  apply le_antisymm (cap _ hu)
  by_contra! bad
  have fr := rd.core
  have modl : Coupled (family a η J) (evaluatedRows a η J) := by
    refine ⟨by simp [P3],by simp [V],?_,?_,?_,⟨u,hu,by omega⟩,cap,?_⟩
    · intro C
      exact joint a η J fr.hη (show rowLinearEquiv C.val ∈ Projection44.H a η J from ⟨C.val,C.property,rfl⟩)
    · exact fun _ _ he => Subtype.ext (rowLinearEquiv.injective he)
    · exact no_common38 _ _ _ rd.nonzero R fr hr.le safe hz hd
    · intro v hv hk
      rw [evaluatedRows_apply] at hk
      exact hd.trans_lt (rank_gap a η J fr.hη loss fr.h1 (by omega) v hv hk)
  exact Coupled.impossible _ _ modl

include rd hr in
theorem small_kernel (hd : 4 ≤ finrank K (D3 a η J)) (loss : no_plane a η J)
    (hb : finrank K (projected a η J) ≤ 4)
    (u : P3 K) (hu : u ≠ 0) : finrank K (evalH a η J u).ker = 2 := by
  have bad (v : P3 K) (hv : v ≠ 0) : 2 ≤ finrank K (evalH a η J v).ker := by
    by_contra! hn
    have e := rank_gap a η J rd.core.hη loss rd.core.h1 (by omega) v hv (by omega)
    omega
  have low := bad _ hu
  by_contra! large
  have cap := row_cap a η J R rd.core u hu
  have sum := extra_budget a η J R f rd hr
  have hi := (size_bound a η J rd.nonzero R rd.core hr).2.1
  have d3 : finrank K (Rank344.D a η) = 3 := by omega
  obtain ⟨w,wn,onto⟩ := row_surjective a η J R f rd hr d3 (if_maximal a η J R f rd hr d3)
  have h := bad w wn
  have sz := (evalH a η J w).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,show finrank K (V K) = 4 by simp [V]] at sz
  have lim := sz.le.trans hb
  omega

end
end Square39
