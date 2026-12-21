module

public import Block344
public import SimplePencil344

@[expose] public section

/-! The two-row case is incompatible with the second row-plane
budget. No classification of projective first labels is needed. -/
namespace Rect33.Low
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable {a : Rect K I} {G : Set I} (B : Block a G)
include B

theorem one_row [IsAlgClosed K] {η : V K} (hr : Fintype.card I = 32) (n : Normal a η) :
    finrank K (a.toCoefficients.supportedTestImage G) = 1 := by
  obtain ⟨H,dH,cols⟩ := B.plane
  have lo := a.supportedTests_capacity H G cols
  rw [dH,B.tests] at lo
  have hi := (plane_test_bound a hr η n H G cols dH).1
  by_contra bad
  have two : finrank K (a.toCoefficients.supportedTestImage G) = 2 := by omega
  obtain ⟨p,b,pn,bn,h⟩ := simple_pencil a G H dH cols B.tests two
  let C := vecMulVec p b
  let J := support a C
  have sub : J ⊆ G := support_le a G C h
  have cn : C ≠ 0 := fun e => ((outerProduct_eq_zero_iff p b).mp e).elim pn bn
  have w := union_span (a:=a) J (G \ J)
  have uniq : J ∪ (G \ J) = G := by
    apply Set.Subset.antisymm (Set.union_subset sub Set.sdiff_subset)
    intro i hi
    by_cases h : i ∈ J
    · exact Or.inl h
    exact Or.inr ⟨hi,h⟩
  rw [uniq] at w
  have off : finrank K (Submodule.span K (a.U '' (G \ J))) ≤ 2 := B.off C h cn
  have sum := slice_inequality a G p b pn bn h
  change finrank K (Submodule.span K (a.U '' J)) +
    finrank K (Submodule.span K (a.V '' G)) ≤ G.ncard + 4 at sum
  have ten := B.ten
  have eight := B.eight
  have small : finrank K (Submodule.span K (a.V '' G)) ≤ 8 := by omega
  have count := second_plane hr G B.tests.le two small
  have mass := a.supportedTestImage_mass G
  rw [two,Fintype.card_fin] at mass
  omega

end
end Rect33.Low

#print axioms Rect33.Low.one_row

