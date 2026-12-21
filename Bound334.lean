module

public import RectSupport
public import Saturation
public import Rank35
public import YangBounds.YangN3

@[expose] public section

/-! Over any field a bilinear formula for format (3,3,4) needs at least
26 products. The conductor infrastructure is imported from MMRank and
the earlier Rank344 formalization. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]
abbrev Alg (K I : Type*) [Field K] [Fintype I] :=
  ExactAlgorithm K (Fin 3) (Fin 3) (Fin 4) I

theorem rank324 [Infinite K] (n : ℕ) (a : ExactAlgorithm K (Fin 3) (Fin 2) (Fin 4) (Fin n)) :
    20 ≤ n := by
  let b := a.rotate.reflect
  have hy : 24 * 4 + 2 ≤ 5 * n := by
    apply YangBounds.YangN3.yang_n3_infinite K (m := 4) (by decide) n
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

variable (a : Alg K I) (η : Fin 3 → K)

theorem line_budget [Infinite K] (L : Submodule K (Fin 3 → K)) (G : Set I)
    (hG : ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S := Fin 3) L)
    (hL : finrank K L = 1) :
    G.ncard + 24 ≤ Fintype.card I + finrank K (a.toCoefficients.supportedTests G) := by
  classical
  have hb := a.reflect.exterior_pair_budget L G hG
  rw [← (a.supportedTestsRadicalEquiv L G hG).finrank_eq] at hb
  obtain ⟨n,⟨b⟩,hn⟩ := a.reflect.exists_rectangular_compression L G hG
  have eq : finrank K ((Fin 3 → K) ⧸ L) = 2 := by
    rw [Submodule.finrank_quotient, hL, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have low : 20 ≤ n := by
    have hr : ∀ d : ExactAlgorithm K (Fin 3) (Fin (finrank K ((Fin 3 → K) ⧸ L)))
        (Fin 4) (Fin n), 20 ≤ n := by
      rw [eq]; exact rank324 n
    exact hr b
  rw [← hn,hL,Fintype.card_fin] at hb
  have hc := G.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card] at hc
  omega

theorem no_point [Infinite K] (hr : Fintype.card I = 25) (hη : η ≠ 0)
    (h1 : (1 : I → K) ∈ M a η) (hgen : MatrixColumnGeneric a.U η) :
    HasNoPointWords (M a η) a.toCoefficients.gamma.range := by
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
  rw [eq, finrank_span_singleton hp.1] at hl
  have he := line_budget a L G cols hl
  have hi := a.supportedTests_internal_budget_of_hyperplane G η hη h1
  have ht := a.supportedTests_capacity L G cols
  rw [Fintype.card_fin] at hi
  rw [hl] at ht
  have hz : a.toCoefficients.supportedTests G = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  obtain ⟨C,rfl⟩ := hw
  have hc : C ∈ a.toCoefficients.supportedTests G := by
    rw [Coefficients.mem_supportedTests]
    exact fun _ h => not_not.mp h
  rw [hz] at hc
  exact hp.1 (by rw [show C = 0 from hc,map_zero])

theorem basic_bounds [IsAlgClosed K] (hη : η ≠ 0) (h1 : (1 : I → K) ∈ M a η)
    (hnz : ∀ x ∈ M a η, ∀ y ∈ a.toCoefficients.betaInto (coordinateHyperplane η),
      x * y = 0 → x = 0 ∨ y = 0)
    (hlen : 8 ≤ Fintype.card I) :
    60 ≤ finrank K (D a η) + finrank K (Z a η) + 2 * Fintype.card I ∧
    finrank K (Z a η) ≤ 6 ∧ 12 + 2 * finrank K (E a η) ≤ Fintype.card I ∧
    finrank K (D a η) ≤ finrank K (E a η) ∧
    (5 ≤ finrank K (Z a η) → finrank K (E a η) ≤ 4) := by
  have hf : finrank K (coordinateHyperplane η) = 2 := by
    have h := finrank_coordinateHyperplane_add_one η hη
    rw [Fintype.card_fin] at h
    omega
  have hq : 1 ≤ Fintype.card (Fin 3) := by decide
  have hf' : finrank K (coordinateHyperplane η) = Fintype.card (Fin 3) - 1 := hf
  have dz := a.restricted_two_conductor_dimension_sum_bound (coordinateHyperplane η)
    1 hq hf' h1 (by decide)
  simp only [Fintype.card_fin] at dz
  change 44 ≤ finrank K (D a η) + finrank K (Z a η) + 2 * (Fintype.card I - 8) at dz
  have eb := a.saturated_physical_length_bound η hη
  simp only [Fintype.card_fin] at eb
  change 12 + 2 * finrank K (E a η) ≤ Fintype.card I at eb
  obtain ⟨hM,hB,_⟩ := a.restricted_dimensions _ 1 hq hf'
  simp only [Fintype.card_fin, mul_one] at hM
  simp only [Fintype.card_fin] at hB
  change finrank K (M a η) = 3 at hM
  have zb : finrank K (Z a η) ≤ 6 := by
    by_cases hzero : Z a η = ⊥
    · rw [hzero,finrank_bot]; omega
    have gro := saturated_growth_of_noZeroDivisors _ _ h1 hzero hnz
    have hi := Submodule.finrank_mono (mul_conductor_le (M a η)
      (a.toCoefficients.betaInto (coordinateHyperplane η)))
    rw [hB] at hi
    exact Nat.le_of_add_le_add_left (a := 3) (by
      rw [hM] at gro
      exact gro.trans (Nat.add_le_add_right hi 1))
  refine ⟨by omega,zb,eb,Submodule.finrank_mono (le_mul_of_one_mem _ _ h1),?_⟩
  intro hz
  have hu : finrank K (Fin 3 → K) = 3 := by simp
  have hs : finrank K (Fin 4 → K) = 4 := by simp
  let B := a.secondConductorIntoFamily η
  have hn := a.secondConductorIntoFamily_nz η hη h1 hnz
  have cap (u : Fin 3 → K) (hu0 : u ≠ 0) : finrank K (blocked B u) ≤ 1 := by
    have hi : Function.Injective (B.flip u) := by
      intro z z' heq
      apply sub_eq_zero.mp
      have hz' : B.flip u (z-z') = 0 := by rw [map_sub, heq, sub_self]
      exact (hn (z-z') u hz').resolve_right hu0
    have he := finrank_le_annihilator_capacity (blocked B u) ⊤ (B.flip u) hi
      (fun _ => le_top) (fun z _ h => mem_blocked.mp h z)
    rw [finrank_top, hf, hs] at he
    change finrank K (Z a η) ≤ _ at he
    omega
  have he := large_z_bound hu hs cap (H_sym a η hη)
  rwa [dim_H] at he

theorem exclude25 [IsAlgClosed K] (hr : Fintype.card I = 25)
    (core : ExactAlgorithm.NormalizedHyperplaneCore a) : False := by
  obtain ⟨η,hη,hF,hgen⟩ := core.generic_column
  have h1 := core.one_mem
  have nz := core.restricted_nz
  rw [hF] at h1 nz
  obtain ⟨dz,zb,eb,de,top⟩ := basic_bounds a η hη h1 nz (by omega)
  have hinv : E a η = D a η := by
    exact (Submodule.eq_of_le_of_finrank_le (le_mul_of_one_mem _ _ h1)
      (show finrank K (E a η) ≤ finrank K (D a η) by omega)).symm
  have hz := invariant_phys_le a η h1 hinv ⊥ (fun C hp =>
    (no_point a η hr hη h1 hgen _ ⟨C,rfl⟩ hp).elim)
  have he := dim_phys a η
  rw [le_bot_iff.mp hz,finrank_bot] at he
  omega

theorem lower334 (a : Alg K I) : 26 ≤ Fintype.card I := by
  exact a.length_gt_of_no_normalized_algClosure (by decide) (by decide) 25
    (fun b h => exclude25 b (Fintype.card_fin 25) h)

theorem rectangular_length_ge_26
    (left : I → (Matrix (Fin 3) (Fin 3) K →ₗ[K] K))
    (right : I → (Matrix (Fin 3) (Fin 4) K →ₗ[K] K))
    (out : I → Matrix (Fin 3) (Fin 4) K)
    (h : ∀ A B, A * B = ∑ i, (left i A * right i B) • out i) :
    26 ≤ Fintype.card I := by
  obtain ⟨b⟩ := Rank344.from_linear_forms left right out h
  exact lower334 b.rotate

end
end Rank334

#print axioms Rank334.lower334
#print axioms Rank334.rectangular_length_ge_26


