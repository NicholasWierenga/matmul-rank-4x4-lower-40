module

public import TwoReduction40
public import DualFirst40
public import CubicTwoStar40

@[expose] public section

/-! Eliminate the two-dimensional full first conductor, leaving the
generic five-dimensional chart. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Three SixLimit
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [CharZero K] [IsAlgClosed K]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {c : I → Kˣ} {S : Set (V K)}

variable [Uncountable K]

theorem dense_low (A : Data a η S 2) (rect : RectBound K 3 33)
    (gen : Polar.Generic a η) (dense : DenseGood a η S 2) : DenseLow a η S := by
  rcases reduce_two A rect gen dense with ⟨d,e⟩|good
  · obtain ⟨f,hf,c,J,R,G⟩ := choose_refined A dense
    have first := no_five rect A gen (by decide) G
    have small := Three.small_dual rect G.rd G.size first
    rw [High39.Last.same_dual] at small
    obtain ⟨T,op,ne,sub,t⟩ := two_maps A rect
    have B : Data a η T 2 := ⟨A.size,A.max,A.thin,A.triples,A.win.prep,op,ne,
      fun g hg => A.win.center _ (sub hg),fun g hg => A.win.dim _ (sub hg)⟩
    exact (no_two_star B rect d e t small).elim
  exact good


end
end Length39.Small

#print axioms Length39.Small.dense_low
