module

public import Geometry
public import MMRank.SecondConductorIntoFamily
public import MMRank.InvariantPointSpan
public import MMRank.AlgebraicClosureReduction
public import MMRank.PointTestRecalibration
public import MMRank.PointTestColumnCore
public import MMRank.PhysicalConductorBounds
public import MMRank.RestrictedTwoConductorBound
public import MMRank.NoZeroDivisorGrowth
public import MMRank.PointWordPhysical

@[expose] public section

/-! Connect the rectangular dimension argument with Ivanov's coordinate modules. -/
namespace Rank344
open MMRank Matrix Module

variable {K P Q S I : Type*} [Field K]
  [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

noncomputable section
variable (a : ExactAlgorithm K P Q S I) (η : Q → K)

abbrev M := a.toCoefficients.alphaOn (coordinateHyperplane η)
abbrev D := conductor a.toCoefficients.gamma.range (M a η)
abbrev E := M a η * D a η
abbrev Z := conductor (a.toCoefficients.betaInto (coordinateHyperplane η)) (M a η)
abbrev Phys := conductorPhysicalSpace a.toCoefficients.gamma (M a η)
abbrev H := (Phys a η).map rowLinearEquiv.toLinearMap

theorem dim_phys [Nonempty Q] : finrank K (Phys a η) = finrank K (E a η) :=
  finrank_conductorPhysicalSpace _ a.gamma_injective _

theorem dim_H [Nonempty Q] : finrank K (H a η) = finrank K (E a η) := by
  rw [H, LinearEquiv.finrank_map_eq, dim_phys]

theorem invariant_phys_le [Nonempty Q]
    (h1 : (1 : I → K) ∈ M a η) (hinv : E a η = D a η)
    (L : Submodule K (Matrix P S K))
    (hf : ∀ C, IsPointWord (M a η) (a.toCoefficients.gamma C) → C ∈ L) :
    Phys a η ≤ L := by
  have hsub : D a η ≤ L.map a.toCoefficients.gamma := by
    apply invariant_le_of_pointWords (M a η) (D a η) _ h1 hinv
    intro w hw hp
    obtain ⟨C, rfl⟩ := conductor_le_of_one_mem a.toCoefficients.gamma.range _ h1 hw
    exact ⟨C, hf C hp, rfl⟩
  intro C hc
  change a.toCoefficients.gamma C ∈ E a η at hc
  rw [hinv] at hc
  obtain ⟨Y, hy, eq⟩ := hsub hc
  rwa [← a.gamma_injective eq]

variable [Nonempty P] [Nonempty Q] [Nonempty S]

omit [Nonempty S] in
theorem H_sym (hη : η ≠ 0) : H a η ≤ jointSymmetrizer (a.secondConductorIntoFamily η) := by
  intro C hc z u v
  exact Subtype.ext (a.conductorPhysicalSpace_le_jointSymmetrizer η hη hc z u v)

omit [Nonempty P] [Nonempty S] in
theorem point_rank (hη : η ≠ 0) (h1 : (1 : I → K) ∈ M a η)
    (C : Matrix P S K) (hc : IsPointWord (M a η) (a.toCoefficients.gamma C)) :
    finrank K (rowLinearEquiv C).range = 1 := by
  obtain ⟨p,s,_,_,he,_⟩ := a.pointWord_test_factors η hη h1 C hc
  have hl : C.rank ≤ 1 := by rw [he]; exact rank_vecMulVec_le _ _
  have hn : C.rank ≠ 0 := by
    intro hz
    exact hc.1 (by rw [(matrix_rank_eq_zero_iff C).mp hz, map_zero])
  rw [rowLinearEquiv_apply, ← matrix_rank_eq_finrank_rowRange]
  omega

omit [Nonempty P] [Nonempty Q] [Nonempty S] in
theorem point_mem (h1 : (1 : I → K) ∈ M a η)
    (C : Matrix P S K) (hc : IsPointWord (M a η) (a.toCoefficients.gamma C)) :
    C ∈ Phys a η := by
  change a.toCoefficients.gamma C ∈ E a η
  exact le_mul_of_one_mem (M a η) (D a η) h1 (hc.mem_conductor ⟨C,rfl⟩)

omit [Nonempty S] in
theorem small_invariant (hp : Fintype.card P = 3)
    (hη : η ≠ 0) (h1 : (1 : I → K) ∈ M a η)
    (hinv : E a η = D a η)
    (cap : ∀ u : P → K, u ≠ 0 → finrank K (blocked (a.secondConductorIntoFamily η) u) ≤ 1) :
    finrank K (E a η) ≤ 3 := by
  rw [← dim_phys]
  by_cases h : ∃ C, IsPointWord (M a η) (a.toCoefficients.gamma C)
  · obtain ⟨C,hc⟩ := h
    have rc := point_rank a η hη h1 C hc
    have hsub : Phys a η ≤ matricesInto (S := P) (rowLinearEquiv C).range := by
      apply invariant_phys_le a η h1 hinv
      intro Y hy
      have hr := point_rank a η hη h1 Y hy
      have hY : rowLinearEquiv Y ∈ H a η := ⟨Y,point_mem a η h1 Y hy,rfl⟩
      have hC : rowLinearEquiv C ∈ H a η := ⟨C,point_mem a η h1 C hc,rfl⟩
      have eq := same_line (by simp [hp]) cap (H_sym a η hη hY) (H_sym a η hη hC) hr rc
      apply (mem_matricesInto _ _).mpr
      rw [rowLinearEquiv_apply] at eq
      exact eq.le
    have hdim := Submodule.finrank_mono hsub
    rwa [finrank_matricesInto, rc, hp, mul_one] at hdim
  · have he := invariant_phys_le a η h1 hinv ⊥ (fun C hc => (h ⟨C,hc⟩).elim)
    rw [le_bot_iff.mp he, finrank_bot]
    omega

omit [Nonempty P] [Nonempty S] in
theorem D_nozero (hη : η ≠ 0) (h1 : (1 : I → K) ∈ M a η)
    (hn : ∀ C ∈ H a η, ∀ u : P → K, u ≠ 0 → C u = 0 → C = 0) :
    ∀ m ∈ M a η, ∀ d ∈ D a η, m * d = 0 → m = 0 ∨ d = 0 := by
  rintro m ⟨A, hA, rfl⟩ d hd hz
  by_cases ha0 : a.toCoefficients.alpha A = 0
  · exact Or.inl ha0
  right
  obtain ⟨u, hu⟩ := hyperplaneInput_surjective η hη ⟨A, hA⟩
  have hu' : (hyperplaneInput η u).val = A := congrArg Subtype.val hu
  have hu0 : u ≠ 0 := by
    intro eq
    apply ha0
    rw [← hu', eq, map_zero]
    exact map_zero _
  obtain ⟨A₀, hA₀, hα⟩ := h1
  obtain ⟨v, hv⟩ := hyperplaneInput_surjective η hη ⟨A₀, hA₀⟩
  have hv' : (hyperplaneInput η v).val = A₀ := congrArg Subtype.val hv
  let w : D a η := ⟨d,hd⟩
  let C := a.conductorMatrix (coordinateHyperplane η) w
  have hcu : C (hyperplaneInput η u) = 0 := by
    apply a.gamma_injective
    dsimp only [C]
    rw [map_zero, a.gamma_conductorMatrix, hu']
    exact hz
  have hcv : a.toCoefficients.gamma (C (hyperplaneInput η v)) = d := by
    dsimp only [C]
    rw [a.gamma_conductorMatrix, hv', hα, one_mul]
  have hmem : C (hyperplaneInput η v) ∈ Phys a η := by
    change a.toCoefficients.gamma _ ∈ E a η
    rw [hcv]
    exact le_mul_of_one_mem (M a η) (D a η) ⟨A₀, hA₀, hα⟩ hd
  have eq : u ᵥ* C (hyperplaneInput η v) = 0 := by
    have h := a.conductorMatrix_hyperplane_reciprocity η hη w u v
    rw [← h]
    rw [show a.conductorMatrix _ w (hyperplaneInput η u) = 0 from hcu, vecMul_zero]
  have hc := hn _ ⟨_,hmem,rfl⟩ u hu0 (by
    change rowLinearEquiv (C (hyperplaneInput η v)) u = 0
    rwa [rowLinearEquiv_apply, Matrix.vecMulLinear_apply])
  have h0 : C (hyperplaneInput η v) = 0 := rowLinearEquiv.injective
    (hc.trans (map_zero rowLinearEquiv).symm)
  rw [← hcv, h0, map_zero]

theorem force_equality [IsAlgClosed K]
    (hp : Fintype.card P = 3) (hq : Fintype.card Q = 4) (hs : Fintype.card S = 4)
    (hr : Fintype.card I = 30)
    (hη : η ≠ 0) (h1 : (1 : I → K) ∈ M a η)
    (hnz : ∀ x ∈ M a η, ∀ y ∈ a.toCoefficients.betaInto (coordinateHyperplane η),
      x * y = 0 → x = 0 ∨ y = 0) :
    E a η = D a η ∧ finrank K (E a η) = 6 := by
  have hf : finrank K (coordinateHyperplane η) = 3 := by
    have := finrank_coordinateHyperplane_add_one η hη
    omega
  have hc : 1 ≤ Fintype.card Q := by omega
  have hf' : finrank K (coordinateHyperplane η) = Fintype.card Q - 1 := by omega
  have hde : D a η ≤ E a η := le_mul_of_one_mem _ _ h1
  have de := Submodule.finrank_mono hde
  have dz := a.restricted_two_conductor_dimension_sum_bound (coordinateHyperplane η)
    1 hc hf' h1 (by omega)
  rw [hp,hq,hs,hr] at dz
  change 48 ≤ finrank K (D a η) + finrank K (Z a η) + 36 at dz
  have eb := a.saturated_physical_length_bound η hη
  rw [hp,hq,hs,hr] at eb
  change 12 + 3 * finrank K (E a η) ≤ 30 at eb
  obtain ⟨hM,hB,_⟩ := a.restricted_dimensions _ 1 hc hf'
  rw [hp, mul_one] at hM
  rw [hs,hq] at hB
  change finrank K (M a η) = 3 at hM
  have zb : finrank K (Z a η) ≤ 10 := by
    by_cases hzero : Z a η = ⊥
    · rw [hzero,finrank_bot]; omega
    have gro := saturated_growth_of_noZeroDivisors _ _ h1 hzero hnz
    have hi := Submodule.finrank_mono (mul_conductor_le (M a η)
      (a.toCoefficients.betaInto (coordinateHyperplane η)))
    rw [hB] at hi
    exact Nat.le_of_add_le_add_left (a := 3) (by
      rw [hM] at gro
      exact gro.trans (Nat.add_le_add_right hi 1))
  by_cases hz : 7 ≤ finrank K (Z a η)
  · have hu : finrank K (P → K) = 3 := by simp [hp]
    have hv : finrank K (S → K) = 4 := by simp [hs]
    have hn := a.secondConductorIntoFamily_nz η hη h1 hnz
    have cap := capacity _ hn hv hf hz
    have he := large_z_bound hu hv cap (H_sym a η hη)
    rw [dim_H] at he
    by_cases hz9 : 9 ≤ finrank K (Z a η)
    · have hn' : ∀ C ∈ H a η, ∀ u : P → K, u ≠ 0 → C u = 0 → C = 0 :=
        fun _ hC _ h0 h1' => no_singular _ hn hu hv hf hz9 (H_sym a η hη hC) h0 h1'
      have he' := high_rank_bound hu hv hn'
      rw [dim_H] at he'
      have hN : D a η ≠ ⊥ := by
        intro h
        have h0 := Submodule.finrank_eq_zero.mpr h
        omega
      have hM0 : M a η ≠ ⊥ := by
        intro h; rw [h,finrank_bot] at hM; omega
      have hg := coordinate_product_growth_of_noZeroDivisors _ _ hM0 hN (D_nozero a η hη h1 hn')
      change finrank K (M a η) + finrank K (D a η) ≤ finrank K (E a η) + 1 at hg
      omega
    · have heq : E a η = D a η :=
        (Submodule.eq_of_le_of_finrank_le hde (by omega)).symm
      have he3 := small_invariant a η hp hη h1 heq cap
      omega
  exact ⟨(Submodule.eq_of_le_of_finrank_le hde (by omega)).symm, by omega⟩

end
end Rank344
