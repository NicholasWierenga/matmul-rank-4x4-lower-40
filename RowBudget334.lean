module

public import Three334
public import MMRank.PhysicalAtomResidual

@[expose] public section

/-! A row plane of the V coefficients cannot contain all nine labels
of three disjoint atoms. The tests supported on a union of atom groups
are in their test span by a sandwich identity. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

theorem rank323 [Infinite K] (n : ℕ) (a : ExactAlgorithm K (Fin 3) (Fin 2) (Fin 3) (Fin n)) :
    15 ≤ n := by
  let b := a.rotate.reflect
  have hy : 24 * 3 + 2 ≤ 5 * n := by
    apply YangBounds.YangN3.yang_n3_infinite K (m := 3) (by decide) n
    refine ⟨fun i => (LinearMap.proj i).comp b.toCoefficients.beta,
      fun i => (LinearMap.proj i).comp b.toCoefficients.alpha, b.W, ?_⟩
    intro A B
    rw [b.exact_formula B A]
    apply Finset.sum_congr rfl
    intro i _
    change (b.toCoefficients.alpha B i * b.toCoefficients.beta A i) • b.W i =
      (b.toCoefficients.beta A i * b.toCoefficients.alpha B i) • b.W i
    rw [mul_comm]
  omega

variable (a : Alg K I)

theorem row_plane_budget [Infinite K] (L : Submodule K (S K)) (G : Set I)
    (hG : ∀ i ∈ G, a.V i ∈ matricesInto (S := Fin 3) L) (hL : finrank K L = 2) :
    G.ncard + 21 ≤ Fintype.card I + finrank K (a.toCoefficients.supportedTests G) := by
  classical
  have hb := a.rotate.exterior_pair_budget L G hG
  have sub : a.rotate.toCoefficients.inputRadical L G ≤ a.toCoefficients.supportedTests G := by
    intro C hC
    rw [Coefficients.mem_supportedTests]
    exact ((Coefficients.mem_inputRadical _ _ _ _).mp hC).2
  obtain ⟨n,⟨b⟩,hn⟩ := a.rotate.exists_rectangular_compression L G hG
  have eq : finrank K ((Fin 4 → K) ⧸ L) = 2 := by
    rw [Submodule.finrank_quotient,hL,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have low : 15 ≤ n := by
    have hr : ∀ d : ExactAlgorithm K (Fin 3) (Fin (finrank K ((Fin 4 → K) ⧸ L)))
        (Fin 3) (Fin n), 15 ≤ n := by
      rw [eq]; exact rank323 n
    exact hr b
  rw [← hn,hL,Fintype.card_fin] at hb
  have hc := G.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card] at hc
  have high := Submodule.finrank_mono sub
  omega

theorem supported_union {J : Type*} [Fintype J] (t : J → a.PhysicalAtom) (G : Set I)
    (HG : ∀ i ∈ G, ∃ j, i ∈ (t j).support) :
    finrank K (a.toCoefficients.supportedTests G) ≤ Fintype.card J := by
  let X : Matrix (Fin 3) (Fin 3) K := Matrix.single 0 0 1
  have tr : trace X = 1 := by simp [X,Matrix.trace]
  let T := ExactAlgorithm.PhysicalAtom.testSpan t
  have sub : a.toCoefficients.supportedTests G ≤ T := by
    intro C hC
    have eq := a.sandwich_trace_identity C X
    rw [tr,one_smul] at eq
    rw [← eq]
    apply T.sum_mem
    intro i _
    by_cases hi : i ∈ G
    · obtain ⟨j,hj⟩ := HG i hi
      exact T.smul_mem _ ((Submodule.span_singleton_le_iff_mem _ _).mpr
        (show (t j).test ∈ T from Submodule.subset_span (Set.mem_range_self j))
        ((t j).sandwich_mem_test_line hj X))
    have zero : trace (a.W i * C) = 0 := (Coefficients.mem_supportedTests _ _ _).mp hC i hi
    rw [zero,zero_smul]
    exact T.zero_mem
  apply (Submodule.finrank_mono sub).trans
  unfold T ExactAlgorithm.PhysicalAtom.testSpan
  rw [← Fintype.range_linearCombination]
  exact LinearMap.finrank_range_le _ |>.trans_eq (by simp)

theorem no_row_plane [Infinite K] (hr : Fintype.card I = 26) (t : Fin 3 → a.PhysicalAtom)
    (ht : Function.Injective (fun j => (t j).support))
    (L : Submodule K (S K)) (dL : finrank K L = 2) (hL : ∀ j, (t j).last ∈ L) : False := by
  classical
  obtain ⟨G,hc,hG,_⟩ := ExactAlgorithm.PhysicalAtom.union_rank_one t ht
  have into (i : I) (hi : i ∈ (G : Set I)) : a.V i ∈ matricesInto (S := Fin 3) L := by
    obtain ⟨j,hj⟩ := (hG i).mp hi
    apply (mem_matricesInto _ _).mpr
    exact ((mem_matricesInto _ _).mp ((t j).V_mem hj)).trans
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (hL j))
  have lo := row_plane_budget a L G into dL
  have hi := supported_union a t G (fun i h => (hG i).mp h)
  rw [Set.ncard_coe_finset,hc,hr] at lo
  simp only [Fintype.card_fin] at lo hi
  omega

end
end Rank334

#print axioms Rank334.no_row_plane
