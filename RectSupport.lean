module

public import CodeIntersection
public import ScalarDirection

@[expose] public section

/-! Exterior and interior support estimates for 31 labels in
format (3,4,4), using the verified 26-product bound in format
(4,2,4). -/
namespace Rank39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

open Rank344

theorem exterior_rect (a : Rect K I) (L : Submodule K (Three K)) (G : Set I)
    (hG : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) L)
    {k r : ℕ} (hk : finrank K L = k) (hrect : RectBound K (3-k) r) :
    G.ncard + 4*k + r ≤ Fintype.card I + finrank K (a.toCoefficients.supportedTests G) := by
  classical
  have hb := a.reflect.exterior_pair_budget L G hG
  rw [← (a.supportedTestsRadicalEquiv L G hG).finrank_eq] at hb
  obtain ⟨n,⟨b⟩,hn⟩ := a.reflect.exists_rectangular_compression L G hG
  have eq : finrank K ((Fin 3 → K) ⧸ L) = 3-k := by
    rw [Submodule.finrank_quotient, hk, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have low : r ≤ n := by
    have hr : RectBound K (finrank K ((Fin 3 → K) ⧸ L)) r := by rw [eq]; exact hrect
    exact hr n b
  rw [← hn, hk,Fintype.card_fin] at hb
  have hc := G.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card] at hc
  omega

theorem supported_zero_rect (a : Rect K I) (η : V K) (hη : η ≠ 0)
    (h1 : (1 : I → K) ∈ Rank344.M a η)
    (L : Submodule K (Three K)) (G : Set I)
    (hG : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) L)
    {k r : ℕ} (hk : finrank K L = k) (hrect : RectBound K (3-k) r)
    (hlen : Fintype.card I < r + 4*k + 3) :
    a.toCoefficients.supportedTests G = ⊥ ∧ G.ncard + 4*k + r ≤ Fintype.card I := by
  have he := exterior_rect a L G hG hk hrect
  have hi := a.supportedTests_internal_budget_of_hyperplane G η hη h1
  have ht := a.supportedTests_capacity L G hG
  rw [Fintype.card_fin] at hi
  have hz : finrank K (a.toCoefficients.supportedTestImage G) = 0 := by omega
  rw [hz,mul_zero] at ht
  exact ⟨Submodule.finrank_eq_zero.mp (by omega), by omega⟩


variable (a : Rect K I) (η : V K)
variable (hr : Fintype.card I = 31) (hη : η ≠ 0) (h1 : (1 : I → K) ∈ M a η)
include hr hη h1

theorem one_label (L : Submodule K (Three K)) (G : Set I)
    (hG : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) L)
    (hl : finrank K L = 1) :
    a.toCoefficients.supportedTests G = ⊥ ∧ G.ncard ≤ 1 := by
  have h := supported_zero_rect a η hη h1 L G hG hl (r := 26) at_two (by omega)
  exact ⟨h.1,by omega⟩

theorem plane_tests (L : Submodule K (Three K)) (G : Set I)
    (hG : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 4) L)
    (hl : finrank K L = 2) :
    finrank K (a.toCoefficients.supportedTests G) ≤ 4 := by
  have he := a.supportedTests_exterior_budget L G hG (by rw [hl]; decide)
  have hi := a.supportedTests_internal_budget_of_hyperplane G η hη h1
  have ht := a.supportedTests_capacity L G hG
  simp only [Fintype.card_fin] at he
  rw [Fintype.card_fin] at hi
  rw [hl] at ht he
  omega

variable (hgen : MatrixColumnGeneric a.U η)
include hgen

theorem no_point : HasNoPointWords (M a η) a.toCoefficients.gamma.range := by
  intro w hw hp
  let d : D a η := ⟨w,hp.mem_conductor hw⟩
  let G := {i | w i ≠ 0}
  obtain ⟨L,hl,cols,_⟩ := a.conductor_support_stationary_columns η hη hgen d
  have eq : (M a η).map (LinearMap.mulRight K w) = Submodule.span K {w} := by
    apply le_antisymm
    · rintro _ ⟨m,hm,rfl⟩
      obtain ⟨c,hc⟩ := hp.2 m hm
      exact Submodule.mem_span_singleton.mpr ⟨c,hc.symm⟩
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨1,h1,one_mul _⟩
  change finrank K L = finrank K ((M a η).map (LinearMap.mulRight K w)) at hl
  rw [eq,finrank_span_singleton hp.1] at hl
  have hz := (one_label a η hr hη h1 L G cols hl).1
  obtain ⟨C,rfl⟩ := hw
  have hc : C ∈ a.toCoefficients.supportedTests G := by
    rw [Coefficients.mem_supportedTests]
    exact fun _ h => not_not.mp h
  rw [hz] at hc
  exact hp.1 (by rw [show C = 0 from hc,map_zero])

theorem no_invariant : noInvariant (M a η) (E a η) := by
  intro U hu inv
  apply le_bot_iff.mp
  apply invariant_le_of_pointWords _ _ _ h1 (le_antisymm inv (le_mul_of_one_mem _ _ h1))
  intro x hx p
  exact (no_point a η hr hη h1 hgen _
    (mul_conductor_le (M a η) a.toCoefficients.gamma.range (hu hx)) p).elim

end
end Rank39
