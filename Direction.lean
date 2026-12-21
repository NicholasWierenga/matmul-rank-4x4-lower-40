module

public import Witness

@[expose] public section

/-! Choose the normalizing column so that distinct normalized first
coefficients have distinct evaluations. A pair of pointwise dependent
operators either coincides after normalization or has a common image
line. The support bound excludes the second option. -/
namespace Projection44
open MMRank Matrix Module
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]

theorem direction_open (U : I → M4 K) :
    ∃ g : MvPolynomial (Fin 4) K, g ≠ 0 ∧
      ∀ η, MvPolynomial.eval η g ≠ 0 → MatrixDirectionGeneric U η := by
  classical
  let m (i j : I) (r s : Fin 4) := matrixVectorPolynomial (U i) r *
    matrixVectorPolynomial (U j) s - matrixVectorPolynomial (U i) s * matrixVectorPolynomial (U j) r
  let Bad := {t : I × I × Fin 4 × Fin 4 // m t.1 t.2.1 t.2.2.1 t.2.2.2 ≠ 0}
  obtain ⟨g,hg,good⟩ := polynomial_open_finset
    (fun t : Bad => m t.val.1 t.val.2.1 t.val.2.2.1 t.val.2.2.2) (fun t => t.property)
  refine ⟨g,hg,?_⟩
  intro η hη i j h x r s
  have hz : m i j r s = 0 := by
    by_contra hn
    apply good η hη ⟨(i,j,r,s),hn⟩
    simp only [m,map_sub,map_mul,matrixVectorPolynomial_eval,h r s,sub_self]
  have he := congrArg (MvPolynomial.eval x) hz
  simpa only [m,map_sub,map_mul,matrixVectorPolynomial_eval,map_zero,sub_eq_zero] using he

omit [Fintype I] in
theorem direction_scale (U : I → M4 K) (η : V K) (h : MatrixDirectionGeneric U η)
    (c : I → K) (hc : ∀ i, c i ≠ 0) :
    MatrixDirectionGeneric (fun i => c i • U i) η := by
  intro i j he x r s
  have eq (y : V K) (a b : Fin 4) :
      ((c i • U i) *ᵥ y) a * ((c j • U j) *ᵥ y) b =
        c i * c j * ((U i *ᵥ y) a * (U j *ᵥ y) b) := by
    simp only [smul_mulVec,Pi.smul_apply,smul_eq_mul]
    ring
  have hh (a b : Fin 4) := he a b
  simp only [eq] at hh ⊢
  rw [h i j (fun a b => mul_left_cancel₀ (mul_ne_zero (hc i) (hc j)) (hh a b)) x r s]

omit [Fintype I] in
theorem common_columns (A B : M4 K) (η p : V K) (hp : p ≠ 0)
    (ha : A *ᵥ η = p) (hb : B *ᵥ η = p) (hne : A ≠ B)
    (all : ∀ x r s, (A *ᵥ x) r * (B *ᵥ x) s = (A *ᵥ x) s * (B *ᵥ x) r) :
    A.transpose ∈ matricesInto (S := Fin 4) (Submodule.span K {p}) ∧
    B.transpose ∈ matricesInto (S := Fin 4) (Submodule.span K {p}) := by
  classical
  let L := Submodule.span K {p}
  let D := B - A
  have hd (x : V K) : D *ᵥ x ∈ L := by
    have hz (r s : Fin 4) : p r * (D *ᵥ x) s - p s * (D *ᵥ x) r = 0 := by
      have h := all (x+η) r s
      rw [mulVec_add,mulVec_add,ha,hb] at h
      simp only [D,sub_mulVec,Pi.sub_apply,Pi.add_apply] at h ⊢
      linear_combination h - all x r s
    obtain ⟨t,ht⟩ := exists_smul_of_cross_products_zero _ _ hp hz
    exact Submodule.mem_span_singleton.mpr ⟨t,ht.symm⟩
  have except (x : V K) (hx : D *ᵥ x ≠ 0) : A *ᵥ x ∈ L := by
    have hz (r s : Fin 4) : (D *ᵥ x) r * (A *ᵥ x) s - (D *ᵥ x) s * (A *ᵥ x) r = 0 := by
      simp only [D,sub_mulVec,Pi.sub_apply]
      linear_combination -(all x r s)
    obtain ⟨t,he⟩ := exists_smul_of_cross_products_zero _ _ hx hz
    rw [he]
    exact L.smul_mem _ (hd x)
  have ex : ∃ x, D *ᵥ x ≠ 0 := by
    by_contra! h
    apply hne
    apply Eq.symm
    apply sub_eq_zero.mp
    ext i j
    simpa [D] using congrFun (h (Pi.single j 1)) i
  obtain ⟨x,hx⟩ := ex
  have first (y : V K) : A *ᵥ y ∈ L := by
    by_cases h : D *ᵥ y = 0
    · have h' : D *ᵥ (x+y) ≠ 0 := by rw [mulVec_add,h,add_zero]; exact hx
      have hval := L.sub_mem (except _ h') (except _ hx)
      rwa [mulVec_add,add_sub_cancel_left] at hval
    · exact except _ h
  constructor
  · apply (mem_matricesInto _ _).mpr
    rintro _ ⟨y,rfl⟩
    rw [Matrix.vecMulLinear_apply,vecMul_transpose]
    exact first _
  · apply (mem_matricesInto _ _).mpr
    rintro _ ⟨y,rfl⟩
    rw [Matrix.vecMulLinear_apply,vecMul_transpose]
    have h := L.add_mem (hd y) (first y)
    rwa [show D = B - A from rfl,sub_mulVec,sub_add_cancel] at h

variable (a : Square K I) (η : V K)

theorem separated_labels (hη : η ≠ 0) (h1 : (1 : I → K) ∈ Rank344.M a η)
    (hg : MatrixDirectionGeneric a.U η) (hr : Fintype.card I ≤ 36) :
    ∀ i j, pts a η i = pts a η j → a.U i = a.U j := by
  classical
  intro i j he
  by_contra hn
  obtain ⟨x,hx⟩ := a.exists_normalizing_row η hη h1
  have hp : pts a η i ≠ 0 := by
    intro h
    have h' := hx i
    rw [show a.U i *ᵥ η = 0 from h,dotProduct_zero] at h'
    exact zero_ne_one h'
  have hl := hg i j (by
    intro r s
    rw [show a.U i *ᵥ η = a.U j *ᵥ η from he,mul_comm])
  obtain ⟨hi,hj⟩ := common_columns _ _ η _ hp rfl he.symm hn hl
  have small := (line_support a η hη h1 (Submodule.span K {pts a η i}) {i,j}
    (by rintro k hk; rcases Set.mem_insert_iff.mp hk with rfl|h
        · exact hi
        · rw [Set.mem_singleton_iff.mp h]; exact hj)
    (finrank_span_singleton hp) hr).2
  have hij : i ≠ j := fun h => hn (congrArg a.U h)
  rw [Set.ncard_pair hij] at small
  omega

theorem many_labels : 16 ≤ (Set.range a.U).ncard := by
  classical
  have hs : Submodule.span K (Set.range a.U) = ⊤ := by
    by_contra h
    obtain ⟨A,hA,hz⟩ := exists_nonzero_trace_annihilator _ h
    apply hA
    apply a.alpha_injective
    rw [map_zero]
    funext i
    exact hz _ (Submodule.subset_span (Set.mem_range_self i))
  have h := finrank_span_le_card (R := K) (Set.range a.U)
  rw [hs,finrank_top,Module.finrank_matrix,Fintype.card_fin,finrank_self,
    Set.toFinset_card,Set.fintypeCard_eq_ncard] at h
  exact h

structure Prepared (a : Square K I) (η : V K) : Prop where
  hη : η ≠ 0
  hgen : MatrixColumnGeneric a.U η
  hreg : regular a η
  hn : a.toCoefficients.NonzeroTerms
  h1 : (1 : I → K) ∈ Rank344.M a η
  hnz : ∀ m ∈ Rank344.M a η, ∀ y ∈ B0 a η, m*y = 0 → m = 0 ∨ y = 0
  hdir : MatrixDirectionGeneric a.U η

theorem prepare [Infinite K] (hn : a.toCoefficients.NonzeroTerms) :
    ∃ b : Square K I, ∃ θ, Prepared b θ := by
  classical
  obtain ⟨f,hf,good⟩ := polynomial_open_matrixSubspaceGeneric
    (fun _ : Unit => (1 : M4 K)) (fun i => (a.V i).mulVecLin.range)
  obtain ⟨q,hq,hd⟩ := direction_open a.U
  obtain ⟨g,hg,hcol⟩ := a.polynomial_open_supported_columns_with hn (by decide)
    (fun _ : Unit => f*q) (fun _ => mul_ne_zero hf hq)
  obtain ⟨θ,hθg⟩ := exists_eval_all_ne_zero (fun _ : Unit => g) (fun _ => hg)
  obtain ⟨hθ,hgen,ha,hb,hfull,he⟩ := hcol θ (hθg ())
  have hfg := he ()
  rw [map_mul,mul_ne_zero_iff] at hfg
  have hreg : regular a θ := by
    intro i hi
    apply LinearMap.injective_iff_surjective.mpr
    intro x
    have h := good θ hfg.1 i () (by simpa only [one_mulVec] using hi) x
    rw [one_mulVec] at h
    exact LinearMap.mem_range.mp h
  obtain ⟨u,core,hF⟩ := a.exists_rescale_normalized_hyperplane_of_supported
    hn θ hθ hgen ha hb hfull
  have h1 := core.one_mem
  have hnz := core.restricted_nz
  rw [hF] at h1 hnz
  let c := fun i => ((u i)⁻¹ : Kˣ).val
  have hc : ∀ i, c i ≠ 0 := fun i => Units.ne_zero _
  refine ⟨a.rescale u,θ,hθ,(matrixColumnGeneric_smul_iff a.U c hc θ).mpr hgen,hreg,
    core.nonzero_terms,h1,hnz,?_⟩
  exact direction_scale a.U θ (hd θ hfg.2) c hc

end
end Projection44
