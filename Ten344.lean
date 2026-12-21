module

public import Hyper344
public import Quadratic344

@[expose] public section

/-! The rank-three points are separated by quadratics on their
kernel vectors, so there are at most ten projective points. -/
namespace Rect33.Five
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K Y : Type*} [Field K] [AddCommGroup Y] [Module K Y]

variable {B : Response K Y} {I : Type*} [Fintype I]

theorem at_most_ten (reg : Regular B)
    (u : I → Three K) (d : ∀ i, Drop B (u i))
    (distinct : ∀ i j, i ≠ j → u i ∉ Submodule.span K {u j}) :
    Fintype.card I ≤ 10 := by
  choose b bn be using fun i => (d i).2
  apply quadratic_count b
  intro i
  obtain ⟨p,hp,q,hq,pn,out⟩ := independent_forms (u i) (d i).1
  obtain ⟨x,y,ne⟩ := separating_minor p q pn out
  obtain ⟨f,hf,ef⟩ := reg.separates _ _ (d i).1 (bn i) (be i) hp
  obtain ⟨g,hg,eg⟩ := reg.separates _ _ (d i).1 (bn i) (be i) hq
  refine ⟨f.comp (B x),g.comp (B y),f.comp (B y),g.comp (B x),?_,?_⟩
  · rw [← ef,← eg] at ne
    exact ne
  intro j hj
  apply minor_zero (mark B (b j) f) (mark B (b j) g) (u i) (u j) (d i).1
    (distinct j i hj) (fiber_iff.mp hf _) (fiber_iff.mp hg _)
  · change f (B (u j) (b j)) = 0
    rw [be,map_zero]
  · change g (B (u j) (b j)) = 0
    rw [be,map_zero]

end
end Rect33.Five

#print axioms Rect33.Five.at_most_ten

