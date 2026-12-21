module

public import ZeroDimension40
public import NoPlane40

@[expose] public section

/-! Exclusion of a zero second conductor on an open set of
normalizing columns, assuming the uniform bound in the rotated slot. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Three
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}

structure Selected (a : Square K I) (η : V K) (J : Chart K) (R : Test K)
    (f : V K) (n : ℕ) : Prop extends Good a η J R f n where
  thin : Thin a η
  mx : MaxChart a η J
  fn : f ≠ 0
  loss : no_plane a η J

theorem choose_selected (A : Data a η S n) (dense : DenseGood a η S n) :
    ∃ f ∈ S, ∃ c J R, Selected (a.rescale c) η J R f n := by
  obtain ⟨T,op,ne,mx⟩ := maximal_charts a η
  obtain ⟨f,⟨hs,ht⟩,c,J,R,G,loss⟩ := dense T op ne
  exact ⟨f,hs,c,J,R,G,A.thin,(mx f ht J R G.ker G.rd.core.hR).rescale c,
    (A.win.center f hs).1,loss⟩

theorem positive [IsAlgClosed K] (rect : RectBound K 3 33)
    (A : Data a η S n) (dense : DenseGood a η S n) : 1 ≤ n := by
  obtain ⟨_,_,_,_,_,G⟩ := choose_selected A dense
  exact G.toGood.no_zero rect G.mx G.thin G.fn G.loss

theorem no_zero [CharZero K] [IsAlgClosed K] [Uncountable K] (rect : RectBound K 3 33)
    (bound : FullAtMost K I 3) (hn : a.toCoefficients.NonzeroTerms)
    (chart : ∃ W : Set (V K), OpenLine K W ∧ W.Nonempty ∧
      ∀ y ∈ W, ∃ c T, Data (a.rescale c) y T 0) : False := by
  obtain ⟨_,_,_,G,dense⟩ := pick_plane_free rect bound hn (by decide : 0 ≤ 3) chart
  exact (by decide : ¬ (1:ℕ) ≤ 0) (positive rect G dense)

end
end Length39.Small

#print axioms Length39.Small.no_zero
