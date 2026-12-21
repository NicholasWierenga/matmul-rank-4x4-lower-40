module

public import BudgetProfile
public import ChartBudget39

@[expose] public section

/-! In the five-map equality case every plane of the chart
contains a row with injective response. A blocked row would put
all labels vanishing there into the combined readings. -/
namespace Length39.Projected
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last High39.Tests


abbrev ChartProfile (a : Square K I) (η f : V K) :=
  Profile (projectedMaps a η f) (coordinateHyperplane f).subtype (chartSpan a η f)

abbrev chartBoth (a : Square K I) (η f : V K) :=
  both (projectedMaps a η f) (coordinateHyperplane f).subtype

theorem profile [Infinite K] (G : Window a η S 7) (hr : Fintype.card I = 39)
    (few : finrank K (fullZ a η) ≤ 6) (hf : f ∈ S) :
    ChartProfile a η f := by
  refine ⟨Nat.add_right_cancel (hyper_dim _ (G.center _ hf).1),Submodule.subtype_injective _,
    high G hr hf,?_,chart_cap G.prep hr f (by rw [G.dim f hf];omega),eval G hr hf⟩
  exact include_all a η (atZ a η f) (coordinateHyperplane f).subtype
    (fun _ h u => block_beta a η h u.property) G.prep.hη _ le_rfl

open scoped Classical
variable [IsAlgClosed K] (P : ChartProfile a η f) (d : finrank K (projectedMaps a η f) = 5)
include P d

theorem blocked_labels (w : coordinateHyperplane f) (wn : w ≠ 0)
    (ker : (rowQ a η f w).ker ≠ ⊥)
    (i : I) (zero : words a η w.val i = 0) :
    chartTest a η f (Pi.single i 1) ∈ chartBoth a η f := by
  obtain ⟨b,hb,bn⟩ := (Submodule.ne_bot_iff _).mp ker
  apply (P.tight_at d wn bn (LinearMap.mem_ker.mp hb)).2
  refine ⟨(chart_eq (a:=a) (η:=η) (f:=f)).ge ⟨_,rfl⟩,?_⟩
  change readAt w.val b (dualTest a η (Pi.single i 1)) = 0
  rw [atom,zero,zero_smul]

theorem avoids_plane (H : Submodule K (coordinateHyperplane f)) (dh : finrank K H = 2) :
    ∃ w ∈ H, w ≠ 0 ∧ (rowQ a η f w).ker = ⊥ := by
  by_contra! bad
  have all (i : I) : chartTest a η f (Pi.single i 1) ∈ chartBoth a η f := by
    let C := ((LinearMap.proj i).comp (words a η)).comp (coordinateHyperplane f).subtype
    have non : (C.domRestrict H).ker ≠ ⊥ := by
      let _ : AddCommGroup H := Submodule.addCommGroup (R:=K) (M:=coordinateHyperplane f) _
      intro bot
      have dim := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=H) (V₂:=K) (C.domRestrict H)
      rw [bot,finrank_bot,dh] at dim
      have cap := (C.domRestrict H).range.finrank_le
      rw [finrank_self] at cap
      omega
    obtain ⟨w,hw,wn⟩ := (Submodule.ne_bot_iff _).mp non
    have nz : w.val ≠ 0 := fun e => wn (Subtype.ext e)
    exact blocked_labels P d w.val nz (bad _ w.property nz) i hw
  have le : chartSpan a η f ≤ chartBoth a η f := by
    rw [chart_eq]
    rintro _ ⟨z,rfl⟩
    have e : ∑ i, z i • (Pi.single i 1 : I → K) = z := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    rw [← e,map_sum]
    exact Submodule.sum_mem _ (fun i _ => by rw [map_smul];exact Submodule.smul_mem _ _ (all i))
  have h := Submodule.finrank_mono le
  rw [P.saturated d,P.mixed d] at h
  contradiction

end
end Length39.Projected
