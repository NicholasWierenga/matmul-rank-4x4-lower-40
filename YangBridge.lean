module

public import Support
public import YangBounds.Transponiert444

@[expose] public section

/-! Use Jeserigk's exact lower bound for the four by two by four format. -/
namespace Projection44
open MMRank Matrix Module

theorem at_two {K : Type*} [Field K] : RectBound K 2 26 := by
  intro n a
  have low := YangBounds.Transponiert444.rank_four_two_four_ge_26 K
  apply (YangBounds.le_tensorRank_iff.mp low) n
  refine ⟨fun i => (LinearMap.proj i).comp a.toCoefficients.beta,
    fun i => (LinearMap.proj i).comp a.toCoefficients.alpha, a.W, ?_⟩
  intro A B
  rw [a.exact_formula B A]
  apply Finset.sum_congr rfl
  intro i _
  change (a.toCoefficients.alpha B i * a.toCoefficients.beta A i) • a.W i =
    (a.toCoefficients.beta A i * a.toCoefficients.alpha B i) • a.W i
  rw [mul_comm]

theorem plane_exclusion {K I : Type*} [Field K] [Fintype I] (a : Square K I)
    (η : V K) (hη : η ≠ 0) (h1 : (1 : I → K) ∈ Rank344.M a η)
    (L : Submodule K (V K)) (G : Set I)
    (hG : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) L)
    (hk : finrank K L = 2) (hlen : Fintype.card I ≤ 36) :
    a.toCoefficients.supportedTests G = ⊥ ∧ G.ncard + 34 ≤ Fintype.card I :=
  plane_support a η hη h1 L G hG hk hlen at_two

end Projection44
