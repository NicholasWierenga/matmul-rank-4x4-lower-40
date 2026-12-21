module

public import RootDetect344

@[expose] public section

/-! Exactly two labels occur at each eigenvalue, both active.
The projected predecessor has dimension two. -/
namespace Rect33.Low.Six
open Matrix Module MMRank Projection44 Rank344 Rank39 Rank38 Square39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] {a : Rect K I} {η : V K}
local instance : AddCommGroup (coordinateHyperplane η) :=
  Submodule.addCommGroup (R:=K) (M:=V K) _
local instance : AddCommGroup (Z a η) :=
  Submodule.addCommGroup (R:=K) (M:=I → K) _
open Rect33.Orbit
namespace Chart
variable {h : Chart a η} {l : Dual K (V K)} {c : K}

variable [IsAlgClosed K] [CharZero K] (r : Root h l c)
variable (hr : Fintype.card I = 32) (nz : ∀ i, a.V i ≠ 0)
include r hr nz

omit r in
theorem blind_nonempty : ∃ f ∈ h.blind l, f.val ≠ 0 := by
  have hi : finrank K (h.visible l) ≤ 2 :=
    (Submodule.finrank_map_le _ _).trans (h.two_pre hr nz)
  have d : finrank K (h.visible l) + finrank K (h.blind l) = finrank K (coordinateHyperplane η) :=
    Subspace.finrank_add_finrank_dualCoannihilator_eq (h.visible l)
  have hf : finrank K (coordinateHyperplane η) = 3 := by
    have := hyper_dim η h.frame.n.nonzero
    omega
  rw [hf] at d
  obtain ⟨f,hf,fn⟩ := (h.blind l).ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (by omega))
  exact ⟨f,hf,fun e => fn (Subtype.ext e)⟩

theorem exactly (f : coordinateHyperplane η) (hf : f ∈ h.blind l) (fn : f.val ≠ 0) :
    h.firing l f = h.slots c := by
  exact Set.eq_of_subset_of_ncard_le (shoots r _ hf)
    ((slots_two r hr nz).trans (shoots_two r _ fn))

theorem pair : (h.slots c).ncard = 2 ∧ h.slots c ⊆ liveSet a η := by
  obtain ⟨f,hf,fn⟩ := blind_nonempty (h:=h) (l:=l) hr nz
  have e := exactly r hr nz f hf fn
  refine ⟨le_antisymm (slots_two r hr nz) ?_,?_⟩
  · rw [← e]
    exact shoots_two r _ fn
  rw [← e]
  exact fun _ hi => hi.1

theorem simple : ∃ v : V K, h.X v = c • v ∧ l v ≠ 0 := by
  obtain ⟨f,hf,fn⟩ := blind_nonempty (h:=h) (l:=l) hr nz
  obtain ⟨i,hi,hn⟩ := fires h l r.ln f.val fn
  have hs := shoots r _ hf (show i ∈ h.firing l f from ⟨hi,hn⟩)
  exact ⟨restrictedRows a η i f,DFunLike.congr_fun (slot_shift r i hs) f,hn⟩

theorem projected_two : finrank K (h.visible l) = 2 := by
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (show (h.slots c).ncard ≠ 0 by
    rw [(pair r hr nz).1];decide)
  let g := (l.comp (restrictedRows a η i)).domRestrict (h.blind l)
  have inj : Function.Injective g := by
    intro x y he
    apply Subtype.ext
    apply sub_eq_zero.mp
    by_contra ne
    have fn : (x.val-y.val).val ≠ 0 := fun e => ne (Subtype.ext e)
    have e := exactly r hr nz _ (Submodule.sub_mem _ x.property y.property) fn
    apply (e.ge hi).2
    exact (show l (restrictedRows a η i (x.val-y.val)) = 0 by
      rw [map_sub,map_sub,sub_eq_zero];exact he)
  have small := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_self] at small
  have d : finrank K (h.visible l) + finrank K (h.blind l) = finrank K (coordinateHyperplane η) :=
    Subspace.finrank_add_finrank_dualCoannihilator_eq (h.visible l)
  have hf : finrank K (coordinateHyperplane η) = 3 := by
    have := hyper_dim η h.frame.n.nonzero
    omega
  have hi : finrank K (h.visible l) ≤ 2 :=
    (Submodule.finrank_map_le _ _).trans (h.two_pre hr nz)
  omega

end Chart
end
end Rect33.Low.Six
#print axioms Rect33.Low.Six.Chart.pair
#print axioms Rect33.Low.Six.Chart.simple
#print axioms Rect33.Low.Six.Chart.projected_two
