module

public import Rectangular32
public import Bound27

@[expose] public section

/-! Support budgets at length 32, using the proved lower bounds
in dimensions (3,3,4), (2,4,4) and (2,3,4). -/
namespace Rect33
open Matrix Module MMRank Rank39 Rank344 Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

theorem unsupported {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    [Nonempty Y] (a : ExactAlgorithm K X Y S I) (G : Set I)
    (small : G.ncard < Fintype.card Y) : a.toCoefficients.supportedTests G = ⊥ := by
  have d := (a.supportedTestImage_mass G).trans (a.rotate.finrank_span_coefficients_le_ncard G)
  have z : finrank K (a.toCoefficients.supportedTestImage G) = 0 := by
    by_contra! big
    exact Nat.not_le_of_lt small ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero big)).trans d)
  have h := a.supportedTests_capacity ⊤ G (fun i _ => (mem_matricesInto _ _).mpr le_top)
  rw [z,mul_zero] at h
  exact Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h)

theorem beta_budget {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    (a : ExactAlgorithm K X Y S I)
    (L : Submodule K (Y → K)) (G : Set I) (hG : ∀ i ∈ G, a.U i ∈ matricesInto (S := X) L)
    {k r : ℕ} (dim : finrank K L = k)
    (low : ∀ n, ExactAlgorithm K X (Fin (Fintype.card Y - k)) S (Fin n) → r ≤ n) :
    G.ncard + Fintype.card S * k + r ≤
      Fintype.card I + finrank K (a.rotate.rotate.toCoefficients.supportedTests G) := by
  have b := a.exterior_pair_budget L G hG
  obtain ⟨n,⟨c⟩,e⟩ := a.exists_rectangular_compression L G hG
  have eq : finrank K ((Y → K) ⧸ L) = Fintype.card Y - k := by
    rw [Submodule.finrank_quotient,dim,Module.finrank_fintype_fun_eq_card]
  have hi : r ≤ n := (show ∀ c : ExactAlgorithm K X (Fin (finrank K ((Y → K) ⧸ L))) S (Fin n),
      r ≤ n by rw [eq];exact low n) c
  have sub : a.toCoefficients.inputRadical L G ≤ a.rotate.rotate.toCoefficients.supportedTests G := by
    intro C h
    rw [Coefficients.mem_supportedTests]
    exact ((Coefficients.mem_inputRadical _ _ _ _).mp h).2
  have f := Submodule.finrank_mono sub
  have count := G.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card] at count
  rw [← e,dim] at b
  omega

omit [Fintype I] in
theorem mono_small (G : Set I) (n : ℕ)
    (small : ∀ H : Set I, H ⊆ G → H.ncard = n+1 → False) : G.ncard ≤ n := by
  by_contra! big
  obtain ⟨H,sub,d⟩ := Set.exists_subset_card_eq (show n+1 ≤ G.ncard from big)
  exact small H sub d

variable (a : Rect K I) (hr : Fintype.card I = 32)
include hr

theorem column_line (η : V K) (n : Normal a η) (L : Submodule K (Three K)) (G : Set I)
    (hG : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) L) (d : finrank K L = 1) :
    a.toCoefficients.supportedTests G = ⊥ ∧ G.ncard ≤ 2 := by
  have h := supported_zero_rect a η n.nonzero n.one L G hG d (r := 26) at_two (by omega)
  exact ⟨h.1,by omega⟩

theorem first_row_line (L : Submodule K (V K)) (G : Set I)
    (hG : ∀ i ∈ G, a.U i ∈ matricesInto (S := Fin 3) L) (d : finrank K L = 1) :
    G.ncard ≤ 1 := by
  apply mono_small
  intro H sub sz
  have b := beta_budget a L H (fun i hi => hG i (sub hi)) d (r := 27)
    (fun _ c => by simpa using Rank334.lower334_27 c)
  rw [unsupported a.rotate.rotate H (by rw [sz];decide),finrank_bot,Fintype.card_fin] at b
  omega

theorem second_row_line (L : Submodule K (V K)) (G : Set I)
    (hG : ∀ i ∈ G, a.V i ∈ matricesInto (S := Fin 4) L) (d : finrank K L = 1) :
    G.ncard ≤ 2 := by
  apply mono_small
  intro H sub sz
  have b := beta_budget a.rotate L H (fun i hi => hG i (sub hi)) d (r := 27)
    (fun _ c => by simpa using Rank334.lower334_27 c.rotate)
  rw [unsupported _ H (by rw [sz]; decide),finrank_bot,Fintype.card_fin] at b
  omega

theorem plane_test_bound (η : V K) (n : Normal a η)
    (L : Submodule K (Three K)) (G : Set I)
    (hG : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) L) (d : finrank K L = 2) :
    finrank K (a.toCoefficients.supportedTestImage G) ≤ 2 ∧
    finrank K (a.toCoefficients.supportedTests G) ≤ 4 ∧
    G.ncard ≤ 8 + finrank K (a.toCoefficients.supportedTests G) := by
  have he := a.supportedTests_exterior_budget L G hG (by rw [d]; decide)
  have hi := a.supportedTests_internal_budget_of_hyperplane G η n.nonzero n.one
  have ht := a.supportedTests_capacity L G hG
  simp only [Fintype.card_fin] at he hi
  rw [d] at ht he
  omega

end
end Rect33

#print axioms Rect33.first_row_line
#print axioms Rect33.second_row_line
#print axioms Rect33.plane_test_bound
