module

public import CompleteSquare

@[expose] public section

/-! A parametrization in which every label has a finite parameter. -/
namespace Rank39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]


def distinctDirections (u : I → Three K) :=
  ∀ i j, i ≠ j → ∀ c : K, u i ≠ c • u j

omit [Fintype I] in
theorem meet_span (u : I → Three K) (h : meetAll u) :
    Submodule.span K (Set.range u) = ⊤ := by
  by_contra hn
  obtain ⟨x,_,hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hn)
  obtain ⟨φ,hφ,hs⟩ := Submodule.exists_le_ker_of_notMem hx
  let a := (dotProductEquiv K (Fin 3)).symm φ
  have eq (v : Three K) : a ⬝ᵥ v = φ v :=
    DFunLike.congr_fun ((dotProductEquiv K (Fin 3)).apply_symm_apply φ) v
  have an : a ≠ 0 := fun h0 => hφ (by rw [← eq,h0,zero_dotProduct])
  obtain ⟨i,hi,_⟩ := h a a an an
  exact hi ((eq _).trans (hs (Submodule.subset_span (Set.mem_range_self i))))

omit [Fintype I] in
theorem conic_point (x : Three K) (hx : conicEq x) (hn : x 0 ≠ 0) :
    x = x 0 • quad (x 1 / x 0) := by
  funext i
  fin_cases i <;> simp [quad]
  · exact (mul_div_cancel₀ _ hn).symm
  · change x 0 * x 2 = x 1 ^ 2 at hx
    rw [div_pow,← hx]
    field_simp

omit [Fintype I] in
theorem transfer_conic (u : I → Three K) (dist : distinctDirections u)
    (A : Square3 K) (an : A.det ≠ 0)
    (eq : ∀ i, conicEq (A *ᵥ u i)) (nz : ∀ i, (A *ᵥ u i) 0 ≠ 0) :
    ∃ t : I → K, Function.Injective t ∧ onConic u t := by
  let r (i : I) := (A *ᵥ u i) 0
  let t (i : I) := (A *ᵥ u i) 1 / r i
  have h (i : I) : u i = r i • (A⁻¹ *ᵥ quad (t i)) := by
    have e : A *ᵥ u i = r i • quad (t i) := conic_point _ (eq i) (nz i)
    have f := congrArg (fun x => A⁻¹ *ᵥ x) e
    change A⁻¹ *ᵥ (A *ᵥ u i) = A⁻¹ *ᵥ (r i • quad (t i)) at f
    rwa [mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr an),
      one_mulVec,mulVec_smul] at f
  refine ⟨t,?_,A⁻¹,?_,fun i => ⟨r i,nz i,h i⟩⟩
  · intro i j e
    by_contra ne
    apply dist i j ne (r i * (r j)⁻¹)
    rw [h i,h j,e,mul_smul,inv_smul_smul₀ (show r j ≠ 0 from nz j)]
  · have e := congrArg Matrix.det (Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr an))
    rw [det_mul,det_one] at e
    exact fun z => zero_ne_one (by rw [← e,z,zero_mul])

theorem parametrize [Infinite K] (u : I → Three K) (overlap : meetAll u)
    (nz : ∀ i, u i ≠ 0) (dist : distinctDirections u)
    (none : ∀ S : Set I, S.ncard ≤ 6 → ¬ detects u S) :
    ∃ t : I → K, Function.Injective t ∧ onConic u t := by
  obtain ⟨e,b,hb⟩ := basis_of_span u (meet_span _ overlap)
  obtain ⟨a,an,eq⟩ := force_mixed u e b hb none
  have ac := coefficients_nonzero _ (meet_change u e.symm overlap) _ an eq
  let A : Square3 K := toStandard a * e.symm.toLinearMap.toMatrix'
  have inv : A.det ≠ 0 := by
    have h : Function.Injective (e.symm.toLinearMap.toMatrix').mulVec := by
      intro x y he
      rw [LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec] at he
      exact e.symm.injective he
    unfold A
    rw [det_mul]
    exact mul_ne_zero (standard_invertible _ ac) (isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp h)))
  have on (i : I) : conicEq (A *ᵥ u i) := by
    unfold A
    rw [← mulVec_mulVec,LinearMap.toMatrix'_mulVec]
    exact standard_eq _ _ (eq i)
  have hi := Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr inv))
  obtain ⟨r,hr⟩ := choose_shift _ (fun i h => nz i (hi (h.trans (mulVec_zero _).symm))) on
  apply transfer_conic _ dist (shiftConic r * A)
  · rw [det_mul];exact mul_ne_zero (shift_invertible r) inv
  · intro i
    rw [← mulVec_mulVec]
    exact shift_eq _ _ (on i)
  · intro i
    rw [← mulVec_mulVec]
    exact hr i

end
end Rank39
