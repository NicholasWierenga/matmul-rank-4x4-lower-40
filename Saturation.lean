module

public import Conductors
public import MMRank.MatrixSubspaceGeneric
public import MMRank.TraceDuality

@[expose] public section

/-! At equality in the physical dimension bound, vary the normalizing column. -/
namespace Rank344
open MMRank Matrix Module
noncomputable section

variable {K P Q S I : Type*} [Field K]
  [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
  [Nonempty P] [Nonempty Q] [Nonempty S]

omit [Nonempty P] [Nonempty S] in
theorem persistent (a : ExactAlgorithm K P Q S I) (η : Q → K)
    (hη : η ≠ 0) (h1 : (1 : I → K) ∈ M a η)
    (hgen : MatrixColumnGeneric a.U η) (hinv : E a η = D a η)
    (θ : Q → K) (hθ : θ ≠ 0) (u : I → Kˣ)
    (hnew : (1 : I → K) ∈ M (a.rescale u) θ) :
    Phys a η ≤ Phys (a.rescale u) θ := by
  apply invariant_phys_le a η h1 hinv
  intro C hC
  obtain ⟨p,s,_,hs,eq,ht⟩ := a.pointWord_test_factors η hη h1 C hC
  let G := {i | a.toCoefficients.gamma C i ≠ 0}
  have hfix : Submodule.span K (a.U '' G) = fixedColumnSpace (Q := Q) p := by
    apply a.span_eq_fixedColumnSpace_of_column_generic η hη hgen G p s hs
    · intro i hi
      rw [← eq]
      exact not_not.mp hi
    · intro i hi
      exact ht _ hi
  apply point_mem _ _ hnew
  apply (a.rescale u).isPointWord_of_fixedColumn_support θ hθ hnew _ _ p
  · intro i hi
    have hi' : i ∈ G := by
      change i ∈ {j | a.toCoefficients.gamma C j ≠ 0}
      rw [← a.gamma_rescale_support u C]
      exact hi
    have hu : a.U i ∈ fixedColumnSpace (Q := Q) p := by
      rw [← hfix]
      exact Submodule.subset_span ⟨i,hi',rfl⟩
    change ((u i)⁻¹ : Kˣ) • a.U i ∈ _
    rw [Units.smul_def]
    exact Submodule.smul_mem _ _ hu
  · intro hz
    have hz' := (a.rescale u).gamma_injective
      (hz.trans (map_zero (a.rescale u).toCoefficients.gamma).symm)
    exact hC.1 (by rw [hz', map_zero])

omit [Nonempty Q] in
theorem line_at_equality {V U : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U] [FiniteDimensional K V]
    (b : V →ₗ[K] U →ₗ[K] K) (hb : Function.Injective b)
    (L : Submodule K V) (W : Submodule K (U →ₗ[K] (Q → K)))
    (θ : Q → K) (hθ : θ ≠ 0) (T : U) (ann : ∀ v ∈ L, b v T = 0)
    (hd : finrank K W ≤ finrank K V + (Fintype.card Q - 1) * finrank K L)
    (hline : ∀ v, separableMap b θ v ∈ W)
    (hsub : ∀ v ∈ L, ∀ x, separableMap b x v ∈ W)
    (f : U →ₗ[K] (Q → K)) (hf : f ∈ W) : f T ∈ Submodule.span K {θ} := by
  let R := W ⊓ (Submodule.span K {θ}).comap (LinearMap.applyₗ T)
  have h : finrank K W ≤ finrank K R := by
    apply hd.trans
    apply finrank_le_of_separable_maps_and_line b hb L R θ hθ
    · intro v
      refine ⟨hline v, ?_⟩
      change b v T • θ ∈ Submodule.span K {θ}
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self θ)
    · intro v hv x
      refine ⟨hsub v hv x, ?_⟩
      change b v T • x ∈ Submodule.span K {θ}
      rw [ann v hv,zero_smul]
      exact Submodule.zero_mem _
  have he : R = W := Submodule.eq_of_le_of_finrank_le inf_le_left h
  exact (show f ∈ R by rwa [he]).2

omit [Nonempty P] [Nonempty S] in
theorem physical_scalar (a : ExactAlgorithm K P Q S I)
    (hp : Fintype.card P = 3) (hq : Fintype.card Q = 4)
    (hs : Fintype.card S = 4) (hr : Fintype.card I = 30)
    (θ : Q → K) (hθ : θ ≠ 0)
    (L : Submodule K (Matrix P S K)) (hL : finrank K L = 6) (hin : L ≤ Phys a θ)
    (T : Matrix S P K) (ht : ∀ C ∈ L, trace (C * T) = 0) (i : I) :
    a.toCoefficients.physicalContraction θ i T ∈ Submodule.span K {θ} := by
  apply line_at_equality matrixTracePairing matrixTracePairing_injective
    L (a.toCoefficients.physicalContractionSpan θ Set.univ) θ hθ T
  · intro C hc
    rw [matrixTracePairing_apply, Matrix.trace_mul_comm, ht C hc]
  · have hu := a.toCoefficients.finrank_physicalContractionSpan_le θ Set.univ
    rw [Set.ncard_univ,Nat.card_eq_fintype_card,hr] at hu
    simpa only [Module.finrank_matrix,finrank_self,Nat.mul_one,hp,hq,hs,hL] using hu
  · exact a.trace_separable_mem_physicalContractionSpan θ
  · exact fun C hc x => a.conductorPhysicalSpace_separable_mem θ hθ Set.univ
      (by intros; trivial) C (hin hc) x
  · exact Submodule.subset_span ⟨⟨i,Set.mem_univ i⟩,rfl⟩

omit [Nonempty P] [Nonempty Q] in
theorem zero_from_lines [Infinite K]
    (X : (P → K) →ₗ[K] (Q → K)) (U : I → (Q → K) →ₗ[K] (P → K))
    (hpq : Fintype.card P < Fintype.card Q)
    (hu : ∀ j, (U j).ker ≠ ⊤) (i : I)
    (h : ∀ θ, θ ≠ 0 → (∀ j, U j θ ≠ 0) → X (U i θ) ∈ Submodule.span K {θ}) :
    X.comp (U i) = 0 := by
  classical
  have hr : X.range ≠ ⊤ := by
    intro ht
    have hle := X.finrank_range_le
    rw [ht, finrank_top] at hle
    simp only [Module.finrank_fintype_fun_eq_card] at hle
    exact (not_le.mpr hpq) hle
  by_contra hn
  let avoid : Option (Option I) → Submodule K (Q → K)
    | none => X.range
    | some none => (X.comp (U i)).ker
    | some (some j) => (U j).ker
  have proper : ∀ j, avoid j ≠ ⊤ := by
    rintro (_ | (_ | j))
    · exact hr
    · exact fun he => hn (LinearMap.ker_eq_top.mp he)
    · exact hu j
  obtain ⟨θ,hθ⟩ := Submodule.exists_forall_notMem_of_forall_ne_top avoid proper
  have h1 : θ ∉ X.range := hθ none
  have h2 : X (U i θ) ≠ 0 := hθ (some none)
  have h3 : ∀ j, U j θ ≠ 0 := fun j => hθ (some (some j))
  have ht : θ ≠ 0 := fun he => h1 (he ▸ X.range.zero_mem)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (h θ ht h3)
  have hc0 : c ≠ 0 := by intro he; apply h2; rw [← hc,he,zero_smul]
  apply h1
  refine ⟨c⁻¹ • U i θ, ?_⟩
  rw [map_smul, ← hc, inv_smul_smul₀ hc0]

omit [Nonempty P] [Nonempty Q] [Nonempty S] in
theorem full_support (a : ExactAlgorithm K P Q S I) (θ : Q → K)
    (hs : ∀ i, a.U i *ᵥ θ ≠ 0) :
    ∀ i, ∃ x ∈ M a θ, x i ≠ 0 := by
  classical
  intro i
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (hs i)
  let A := hyperplaneInput θ (Pi.single j 1)
  refine ⟨a.toCoefficients.alpha A.val,⟨A.val,A.property,rfl⟩,?_⟩
  dsimp only [A]
  rw [Coefficients.alpha_hyperplaneInput_apply, single_dotProduct, one_mul]
  exact hj

omit [Nonempty P] [Nonempty S] in
theorem impossible_saturation [Infinite K] (a : ExactAlgorithm K P Q S I)
    (hp : Fintype.card P = 3) (hq : Fintype.card Q = 4)
    (hs : Fintype.card S = 4) (hr : Fintype.card I = 30)
    (η : Q → K) (hη : η ≠ 0)
    (h1 : (1 : I → K) ∈ M a η) (hgen : MatrixColumnGeneric a.U η)
    (hinv : E a η = D a η) (hd : finrank K (E a η) = 6) : False := by
  classical
  have he : finrank K (Phys a η) = 6 := (dim_phys a η).trans hd
  have hproper : Phys a η ≠ ⊤ := by
    intro eq
    rw [eq, finrank_top] at he
    simp only [Module.finrank_matrix,hp,hs,
      finrank_self,mul_one] at he
    omega
  obtain ⟨T,hT,ann⟩ := exists_nonzero_trace_annihilator _ hproper
  have huv : ∀ j, (a.U j).mulVecLin.ker ≠ ⊤ := by
    obtain ⟨x,hx⟩ := a.exists_normalizing_row η hη h1
    intro j hker
    have hzero : a.U j *ᵥ η = 0 := LinearMap.mem_ker.mp
      (show η ∈ (a.U j).mulVecLin.ker by rw [hker]; trivial)
    have := hx j
    rw [hzero, dotProduct_zero] at this
    exact zero_ne_one this
  have hz (i : I) : a.toCoefficients.physicalContraction η i T = 0 := by
    let X := (a.V i).mulVecLin.comp T.mulVecLin
    have hy : X.comp (a.U i).mulVecLin = 0 := by
      apply zero_from_lines X (fun j => (a.U j).mulVecLin) (by omega) huv i
      intro θ hθ hgood
      obtain ⟨u, hu⟩ := a.toCoefficients.exists_rescale_one_mem_alphaOn
        (coordinateHyperplane θ) (full_support a θ hgood)
      have hsub := persistent a η hη h1 hgen hinv θ hθ u hu
      have hm := physical_scalar (a.rescale u) hp hq hs hr θ hθ _ he hsub T ann i
      have hh := Submodule.smul_mem (Submodule.span K {θ}) (u i : K) hm
      simpa [Coefficients.physicalContraction_apply, ExactAlgorithm.rescale,
        Coefficients.rescale, Units.smul_def, Matrix.smul_mulVec, Matrix.mulVec_smul,
        smul_smul, X] using hh
    exact DFunLike.congr_fun hy η
  obtain ⟨u,hu⟩ := exists_dotProduct_eq_one η hη
  have h := a.physicalContraction_reconstruction η T u
  apply hT
  simpa [hz, hu, dotProduct_comm] using h.symm

theorem rectangular [IsAlgClosed K] (a : ExactAlgorithm K P Q S I)
    (hp : Fintype.card P = 3) (hq : Fintype.card Q = 4)
    (hs : Fintype.card S = 4) (hr : Fintype.card I = 30)
    (core : ExactAlgorithm.NormalizedHyperplaneCore a) : False := by
  obtain ⟨η,hη,hF,hgen⟩ := core.generic_column
  have h1 := core.one_mem
  have nz := core.restricted_nz
  rw [hF] at h1 nz
  obtain ⟨hinv,hd⟩ := force_equality a η hp hq hs hr hη h1 nz
  exact impossible_saturation a hp hq hs hr η hη h1 hgen hinv hd

theorem lower344 (a : ExactAlgorithm K P Q S I)
    (hp : Fintype.card P = 3) (hq : Fintype.card Q = 4) (hs : Fintype.card S = 4) :
    31 ≤ Fintype.card I := by
  exact a.length_gt_of_no_normalized_algClosure (by rw [hp,hq]; decide) (by omega) 30
    (fun b h => rectangular b hp hq hs (Fintype.card_fin 30) h)

end
end Rank344
