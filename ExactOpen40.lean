module

public import Axes40

@[expose] public section

/-! Exact charts span the whole parameter space. Their existence forces exactly three full maps. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.DoubleColumn Length39.Projected High39.Tests Length39.Three

def exactSet (a : Square K I) (η : V K) := {f | ExactChart a η f}

namespace JumpSet
variable [IsAlgClosed K] [CharZero K] (A : JumpSet a η S)
include A

theorem sharp (rect : RectBound K 3 33)
    (high : ∀ f ∈ S, 3 ≤ finrank K (standard a η f)) : ∃ f ∈ S, ExactChart a η f := by
  obtain ⟨f,hf,d⟩ := A.witness rect
  have sub : (dualTest a η).ker ≤ (chartTest a η f).ker := by
    intro z hz
    rw [LinearMap.mem_ker,chartTest,LinearMap.comp_apply,LinearMap.mem_ker.mp hz,map_zero]
  have lo : finrank K (chartTest a η f).ker ≤ finrank K (dualTest a η).ker := by
    have e := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=I → K)
      (V₂:=Space K (coordinateHyperplane f)) (chartTest a η f)
    have e' := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=I → K)
      (V₂:=Double K) (dualTest a η)
    rw [chart_eq] at d
    exact (show ∀ a b c d e : ℕ, a+b=e → c+d=e → 26 ≤ a → c=26 → b≤d by omega)
      _ _ _ _ _ e e' d (A.exact_dual rect)
  exact ⟨f,hf,scene_of_data A.data rect,A.data.win.dim _ hf,A.full,high _ hf,
    (A.good _ hf).2.2,(Submodule.eq_of_le_of_finrank_le sub lo).symm⟩

theorem gap (rect : RectBound K 3 33) : Nonempty (Gap a η) :=
  (gap_of_26 (scene_of_data A.data rect) (A.exact_dual rect)).1

theorem three_maps (rect : RectBound K 3 33) : finrank K (fullMaps a η) = 3 := by
  apply le_antisymm _ (A.three rect)
  by_contra! high
  obtain ⟨f,hf,four⟩ := four_attained A.data A.full high
  obtain ⟨T,op,ft,sub,_,_,more⟩ := keep_rank A.data hf (fullMaps a η)
  have B := A.shrink_to op ⟨f,ft⟩ sub
  obtain ⟨g,hg,eq⟩ := B.sharp rect (fun g hg => (by decide : 3 ≤ 4).trans (four.trans (more _ hg)))
  obtain ⟨G⟩ := A.gap rect
  exact (by decide : ¬(4:ℕ) ≤ 3) ((four.trans (more _ hg)).trans_eq (eq.size G).2)

theorem dense (rect : RectBound K 3 33) (T : Set (V K)) (op : OpenLine K T) (ne : T.Nonempty) :
    ∃ f ∈ T, ExactChart a η f := by
  have d := A.three_maps rect
  obtain ⟨U,ou,nu,good⟩ := generic_three d.le
  let W := (S ∩ T) ∩ U
  have live : W.Nonempty := meet_open _ _ (A.data.win.line.inter op) ou
    (meet_open _ _ A.data.win.line op A.data.win.live ne) nu
  let B := A.shrink_to ((A.data.win.line.inter op).inter ou) live (fun _ h => h.1.1)
  obtain ⟨f,hf,eq⟩ := B.sharp rect (fun g hg => ((good g hg.2).trans d).ge)
  exact ⟨f,hf.1.2,eq⟩

theorem all_exact (rect : RectBound K 3 33) (L : Submodule K (V K))
    (sub : ∀ f ∈ exactSet a η, f ∈ L) : L = ⊤ := by
  by_contra bad
  obtain ⟨x,_,hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr bad)
  obtain ⟨f,hf,e⟩ := A.dense rect _ (outside_open _) ⟨x,hx⟩
  exact hf (sub f e)

end JumpSet

end
end Length39.Four
