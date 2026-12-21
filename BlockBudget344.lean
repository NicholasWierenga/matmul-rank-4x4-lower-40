module

public import LowWindow344
public import YangBounds.Statements

@[expose] public section

/-! Yang's bound in dimension three and a row-plane estimate
for the second factors. -/
namespace Rect33.Low
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

theorem r423 (r : ℕ) (a : ExactAlgorithm K (Fin 4) (Fin 2) (Fin 3) (Fin r)) :
    20 ≤ r := by
  have low : 24 * 4 + 2 ≤ 5 * r := by
    refine YangBounds.yang_theorem_one_algorithm K 4 (by decide) ?_
    refine ⟨fun i => (LinearMap.proj i).comp a.toCoefficients.beta,
      fun i => (LinearMap.proj i).comp a.toCoefficients.alpha,a.W,?_⟩
    intro A B
    rw [a.exact_formula B A]
    apply Finset.sum_congr rfl
    intro i _
    change (a.toCoefficients.alpha B i * a.toCoefficients.beta A i) • a.W i =
      (a.toCoefficients.beta A i * a.toCoefficients.alpha B i) • a.W i
    rw [mul_comm]
  omega

variable {a : Rect K I}

theorem second_plane (hr : Fintype.card I = 32) (G : Set I)
    (d : finrank K (a.toCoefficients.supportedTests G) ≤ 2)
    (h : finrank K (a.toCoefficients.supportedTestImage G) = 2)
    (small : finrank K (Submodule.span K (a.V '' G)) ≤ 8) :
    G.ncard ≤ 8 := by
  let R := a.toCoefficients.supportedTestImage G
  have eq : matricesInto (S:=Fin 4) R = Submodule.span K (a.V '' G) := by
    apply Submodule.eq_of_le_of_finrank_le (a.matricesInto_supportedTestImage_le_span G)
    rw [finrank_matricesInto,Fintype.card_fin,show finrank K R = 2 from h]
    exact small
  have cols (i : I) (hi : i ∈ G) : a.V i ∈ matricesInto (S:=Fin 4) R :=
    eq.ge (Submodule.subset_span ⟨i,hi,rfl⟩)
  have b := beta_budget a.rotate R G cols h (r:=20) r423
  rw [hr,Fintype.card_fin] at b
  change G.ncard + 3*2 + 20 ≤ 32 + finrank K (a.toCoefficients.supportedTests G) at b
  omega

theorem span_small (G : Set I) (small : G.ncard ≤ 2) :
    finrank K (Submodule.span K (a.U '' G)) ≤ 2 :=
  (a.finrank_span_coefficients_le_ncard G).trans small

theorem union_span (G J : Set I) :
    finrank K (Submodule.span K (a.U '' (G ∪ J))) ≤
      finrank K (Submodule.span K (a.U '' G)) + finrank K (Submodule.span K (a.U '' J)) := by
  rw [Set.image_union,Submodule.span_union]
  have e := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span K (a.U '' G)) (Submodule.span K (a.U '' J))
  omega

theorem one_point (hr : Fintype.card I = 32) {η : V K} (n : Normal a η)
    (dir : MatrixDirectionGeneric a.U η)
    (G : Set I) (same : ∀ i ∈ G, ∀ j ∈ G, points a η i = points a η j) :
    finrank K (Submodule.span K (a.U '' G)) ≤ 2 := by
  by_cases sm : G.ncard ≤ 2
  · exact span_small G sm
  obtain ⟨i,hi⟩ := Set.nonempty_of_ncard_ne_zero (by omega : G.ncard ≠ 0)
  have common (j k : I) (hj : j ∈ G) (hk : k ∈ G) (diff : a.U j ≠ a.U k) :
      (a.U j).transpose ∈ matricesInto (S:=Fin 4) (Submodule.span K {points a η i}) ∧
      (a.U k).transpose ∈ matricesInto (S:=Fin 4) (Submodule.span K {points a η i}) := by
    apply RectDirection.common_columns _ _ η _ (nonzero_points a η n i)
      (same _ hj _ hi) (same _ hk _ hi) diff
    apply dir j k
    intro r s
    rw [show a.U j *ᵥ η = a.U k *ᵥ η from same _ hj _ hk,mul_comm]
  by_cases all : ∀ j ∈ G, a.U j = a.U i
  · have sub : Submodule.span K (a.U '' G) ≤ Submodule.span K {a.U i} := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      rw [all _ hj]
      exact Submodule.mem_span_singleton_self _
    have low := (Submodule.finrank_mono sub).trans (finrank_span_le_card (R:=K) {a.U i})
    rw [Set.toFinset_singleton,Finset.card_singleton] at low
    omega
  push Not at all
  obtain ⟨k,hk,diff⟩ := all
  exfalso
  apply sm
  refine (column_line a hr η n _ G ?_ (finrank_span_singleton (nonzero_points a η n i))).2
  intro j hj
  by_cases h : a.U j = a.U i
  · rw [h]
    exact (common k i hk hi diff).2
  exact (common j i hj hi h).1

end
end Rect33.Low

#print axioms Rect33.Low.second_plane
#print axioms Rect33.Low.one_point

