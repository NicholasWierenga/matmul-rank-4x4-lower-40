module

public import Rank35
public import MMRank.SupportedTestBudgets

@[expose] public section

/-!
Support restrictions in a square formula, with a parameter for the lower
bound on the rectangular format left after removing a column subspace.
-/
namespace Projection44
open MMRank Matrix Module
noncomputable section

abbrev V (K : Type*) := Fin 4 → K
abbrev Square (K I : Type*) [Field K] [Fintype I] :=
  ExactAlgorithm K (Fin 4) (Fin 4) (Fin 4) I

variable {K I : Type*} [Field K] [Fintype I]

def RectBound (K : Type*) [Field K] (k r : ℕ) : Prop :=
  ∀ n : ℕ, ExactAlgorithm K (Fin 4) (Fin k) (Fin 4) (Fin n) → r ≤ n

theorem at_three : RectBound K 3 31 := by
  intro n a
  simpa only [Fintype.card_fin] using Rank344.lower344 a.rotate rfl rfl rfl

theorem external (a : Square K I) (L : Submodule K (V K)) (G : Set I)
    (hG : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) L)
    {k r : ℕ} (hk : finrank K L = k) (hrect : RectBound K (4-k) r) :
    G.ncard + 4*k + r ≤ Fintype.card I + finrank K (a.toCoefficients.supportedTests G) := by
  classical
  have hb := a.reflect.exterior_pair_budget L G hG
  rw [← (a.supportedTestsRadicalEquiv L G hG).finrank_eq] at hb
  obtain ⟨n,⟨b⟩,hn⟩ := a.reflect.exists_rectangular_compression L G hG
  have eq : finrank K ((Fin 4 → K) ⧸ L) = 4-k := by
    rw [Submodule.finrank_quotient, hk, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have low : r ≤ n := by
    have hr : RectBound K (finrank K ((Fin 4 → K) ⧸ L)) r := by rw [eq]; exact hrect
    exact hr n b
  rw [← hn, hk,Fintype.card_fin] at hb
  have hc := G.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card] at hc
  omega

theorem supported_zero (a : Square K I) (η : V K) (hη : η ≠ 0)
    (h1 : (1 : I → K) ∈ Rank344.M a η)
    (L : Submodule K (V K)) (G : Set I)
    (hG : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) L)
    {k r : ℕ} (hk : finrank K L = k) (hrect : RectBound K (4-k) r)
    (hlen : Fintype.card I < r + 4*k + 3) :
    a.toCoefficients.supportedTests G = ⊥ ∧ G.ncard + 4*k + r ≤ Fintype.card I := by
  have he := external a L G hG hk hrect
  have hi := a.supportedTests_internal_budget_of_hyperplane G η hη h1
  have ht := a.supportedTests_capacity L G hG
  rw [Fintype.card_fin] at hi
  have hz : finrank K (a.toCoefficients.supportedTestImage G) = 0 := by omega
  rw [hz,mul_zero] at ht
  exact ⟨Submodule.finrank_eq_zero.mp (by omega), by omega⟩

theorem line_support (a : Square K I) (η : V K) (hη : η ≠ 0)
    (h1 : (1 : I → K) ∈ Rank344.M a η)
    (L : Submodule K (V K)) (G : Set I)
    (hG : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) L)
    (hk : finrank K L = 1) (hlen : Fintype.card I ≤ 36) :
    a.toCoefficients.supportedTests G = ⊥ ∧ G.ncard + 35 ≤ Fintype.card I := by
  have h := supported_zero a η hη h1 L G hG hk (r := 31) at_three (by omega)
  exact ⟨h.1, by omega⟩

theorem plane_support (a : Square K I) (η : V K) (hη : η ≠ 0)
    (h1 : (1 : I → K) ∈ Rank344.M a η)
    (L : Submodule K (V K)) (G : Set I)
    (hG : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) L)
    (hk : finrank K L = 2) (hlen : Fintype.card I ≤ 36)
    (lower : RectBound K 2 26) :
    a.toCoefficients.supportedTests G = ⊥ ∧ G.ncard + 34 ≤ Fintype.card I := by
  have h := supported_zero a η hη h1 L G hG hk (r := 26) lower (by omega)
  exact ⟨h.1, by omega⟩

end
end Projection44
