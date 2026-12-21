module

public import QuietStrand40
public import FullColumns40
public import DualLoss40

@[expose] public section

/-! If the full dual dimension reaches twenty-six, the generic
projected columns come from full columns. The dimension after
restriction is therefore at most twenty-five in every case. -/
namespace Length39.FiveJump
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth DefectRatio Length39.Section Length39.Section.System
open Length39.Projected High39.Tests
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {v f r : V K}
variable {L E : Submodule K (I → K)}
variable {H : Submodule K (V K)} {D : Submodule K (Maps K)}


theorem positive_first (A : Data a η S 5) (hf : f ∈ S)
    {c : I → Kˣ} {J : Chart K} {R : Test K} (rd : Ready (a.rescale c) η J R f) :
    0 < finrank K (D3 (a.rescale c) η J) := by
  have h := (Projection44.budget _ _ _ rd.core.hη (rows_inj _ _ rd.core.hR)
    rd.core.h1 rd.core.hnz).1
  rw [A.size,projected_dimension _ _ _ _ _ _ rd (A.win.center _ hf).1,A.win.dim _ hf] at h
  omega

theorem full_four [Infinite K] (F : Family a η S 5 v) (big : 4 ≤ finrank K (fullMaps a η)) :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ T ⊆ S ∧
      ∀ g ∈ T, (fullMaps a η).map (restrict g) = projectedMaps a η g := by
  let D := fullMaps a η
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  have some : ∃ f ∈ S, 4 ≤ finrank K (D.map (restrict f)) := by
    by_contra! low
    obtain ⟨f,hf⟩ := F.window.live
    obtain ⟨p,_,pn,_,_,_,_,pf,_⟩ := pair_of_units F.window F.size hf
    have cost := loss_budget D F.window.line hf pn ((dotProduct_comm f p).trans pf)
      3 (fun g hg => Nat.le_of_lt_succ (low _ hg))
    exact (show ∀ d m : ℕ,4 ≤ d → 2 ≤ m → 3*(d-3)+m ≤ d → False by omega)
      _ _ big (F.two pn) cost
  obtain ⟨f,hf,high⟩ := some
  let W := wedge (K:=K) (X:=D) (Y:=V K) D.subtype v
  let P := {g | finrank K (W g).ker ≤ finrank K D - 4}
  have op : OpenLine K P := kernel_open W _
  have eq (g : V K) (hg : g ∈ S) : (W g).ker =
      fibre (K:=K) (X:=D) (Y:=V K) D.subtype g :=
    wedge_ker (K:=K) (X:=D) (Y:=V K) D.subtype v g (F.good g hg)
  have fp : f ∈ P := by
    change finrank K (W f).ker ≤ finrank K D - 4
    rw [eq _ hf]
    exact (show ∀ d m k : ℕ,4 ≤ m → m+k=d → k ≤ d-4 by omega) _ _ _ high (loss_eq D f)
  refine ⟨S ∩ P,F.window.line.inter op,⟨f,hf,fp⟩,Set.inter_subset_left,?_⟩
  rintro g ⟨hg,hp⟩
  apply Submodule.eq_of_le_of_finrank_le (mapped_full _ _ _)
  apply (F.upper _ hg).trans
  change finrank K (W g).ker ≤ finrank K D - 4 at hp
  rw [eq g hg] at hp
  exact (show ∀ d m k : ℕ,4 ≤ d → m+k=d → k ≤ d-4 → 4 ≤ m by omega)
    _ _ _ big (loss_eq D g) hp

theorem chart_twenty_five [IsAlgClosed K] (A : Data a η S 5) (rect : RectBound K 3 33)
    (four : finrank K (fullZ a η) = 4) :
    ∃ T : Set (V K), OpenLine K T ∧ T.Nonempty ∧ T ⊆ S ∧
      ∀ g ∈ T, finrank K (chartSpan a η g) ≤ 25 := by
  by_cases low : finrank K (dualTest a η).range ≤ 25
  · exact ⟨S,A.win.line,A.win.live,Set.Subset.rfl,fun _ _ =>
      (Submodule.finrank_map_le _ _).trans low⟩
  obtain ⟨T,v,_,_,sub,J⟩ := restrict_case A rect four
  have high : finrank K (dualTest a η).range = 26 := le_antisymm J.dual_six (Nat.lt_of_not_ge low)
  have pos : 0 < finrank K (planeValues a η) := by
    have m := response_two A.win.prep four.ge η A.win.prep.hη
    exact (show (0:ℕ) < 2 by decide).trans_le (m.trans
      (Submodule.finrank_mono (le_iSup (fun x => (response a η x).range) η)))
  have big : 4 ≤ finrank K (fullMaps a η) := by
    apply le_trans _ (Three.response_to_columns a η)
    by_contra! no
    exact no_dual_26 A rect pos (no.trans_eq four.symm) high
  obtain ⟨U,op,ne,inc,upper⟩ := Projected.jump_four J.window A.size (by omega)
  let F : Family a η U 5 v := ⟨⟨shrink J.window op ne inc,J.core,fun g hg => J.good _ (inc hg)⟩,
    A.size,by decide,upper⟩
  obtain ⟨W,ow,nw,sw,eq⟩ := full_four F big
  have le := sw.trans (inc.trans sub)
  refine ⟨W,ow,nw,le,?_⟩
  intro g hg
  have d := lose A.win.prep A.size (A.win.center g (le hg)).1
    (by rw [four,A.win.dim g (le hg)];decide) (eq _ hg)
  rw [high] at d
  exact Nat.le_of_lt_succ d

end
end Length39.FiveJump
#print axioms Length39.FiveJump.chart_twenty_five
