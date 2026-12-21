module

public import TwoEvaluated40

@[expose] public section

/-! At most one independent test is supported on labels with at most two evaluated dimensions. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


variable {G : Set I}

theorem support_core (a : Square K I) (G : Set I) :
    finrank K (a.toCoefficients.supportedTests G) ≤
      finrank K (groupCore a G) * finrank K (a.toCoefficients.supportedTestImage G) := by
  let F := groupCore a G
  let T := a.toCoefficients.supportedTests G
  let f := rowLinearEquiv.toLinearMap.comp T.subtype
  have range (C : T) : (f C).range ≤ a.toCoefficients.supportedTestImage G := by
    dsimp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [rowLinearEquiv_apply]
    exact le_iSup (fun D : T => D.val.vecMulLinear.range) C
  have hk (C : T) : coordinateOrthogonal F ≤ (f C).ker := by
    intro x hx
    change (rowLinearEquiv C.val) x = 0
    rw [rowLinearEquiv_apply,vecMulLinear_apply]
    funext j
    have col : C.val *ᵥ Pi.single j 1 ∈ F := by
      intro y
      rw [← Matrix.mul_vecMulVec]
      exact a.mul_mem_span_of_gamma_supported G _ ((Coefficients.mem_supportedTests _ _ _).mp C.property) _
    have h := hx _ col
    change (C.val *ᵥ Pi.single j 1) ⬝ᵥ x = 0 at h
    rw [dotProduct_comm, dotProduct_mulVec,dotProduct_single,mul_one] at h
    exact h
  have hb := finrank_le_annihilator_capacity _ _ f
    (rowLinearEquiv.injective.comp (Submodule.injective_subtype _)) range hk
  have hd := finrank_coordinateOrthogonal F
  have hf := Submodule.finrank_le F
  simp only [Module.finrank_fintype_fun_eq_card] at hb hf
  change _ ≤ finrank K F * _
  rw [hd,Nat.sub_sub_self hf] at hb
  exact hb

theorem supported_one [Infinite K] (rect : RectBound K 3 33) (hn : a.toCoefficients.NonzeroTerms)
    (hr : Fintype.card I = 39) (mx : Maximal a η) (d : finrank K (evaluated a η G) ≤ 2) :
    finrank K (a.toCoefficients.supportedTests G) ≤ 1 := by
  by_contra! high
  have small := group_small hn hr mx d
  have cap := support_core a G
  have core : finrank K (groupCore a G) = 1 := by
    by_contra bad
    rw [show finrank K (groupCore a G) = 0 by omega,zero_mul] at cap
    omega
  rw [core,one_mul] at cap
  have low := a.supportedTestImage_mass G
  rw [Fintype.card_fin] at low
  have width : finrank K (Submodule.span K (a.V '' G)) ≤ G.ncard :=
    a.rotate.finrank_span_coefficients_le_ncard G
  have budget := split_columns rect hn hr mx d core (by omega)
  have two : finrank K (a.toCoefficients.supportedTestImage G) = 2 := by omega
  have full := Submodule.eq_of_le_of_finrank_le (a.matricesInto_supportedTestImage_le_span G)
    (by rw [finrank_matricesInto,Fintype.card_fin];omega)
  have bound := Length39.row_plane a hn hr.le G _ two
    (fun i hi => full.ge (Submodule.subset_span ⟨i,hi,rfl⟩))
  omega

theorem row_supported_one [Infinite K] (rect : RectBound K 3 33) {n : ℕ}
    (A : Data a η S n) (hf : f ∈ S) (w : coordinateHyperplane f) (wn : w ≠ 0) :
    finrank K (a.toCoefficients.supportedTests {i | words a η w.val i = 0}) ≤ 1 := by
  obtain ⟨fn,c,J,R,_,rd,_⟩ := A.win.center f hf
  obtain ⟨u,hu⟩ := (chart_image f fn J R rd.core.hR rd.hf).ge w.property
  have un : u ≠ 0 := fun h => wn (Subtype.ext (hu.symm.trans (by rw [h,map_zero];rfl)))
  apply supported_one rect A.win.prep.hn A.size A.max
  have d := (small_span (a.rescale c) η J (rows_inj _ _ rd.core.hR) rd.core.hg
    {i | words a η w.val i = 0} u un (by
      intro i hi
      change a.toCoefficients.alpha (vecMulVec η w.val) i = 0 at hi
      rw [← hu] at hi
      change (a.toCoefficients.rescale c).alpha (vecMulVec η (J.vecMulLinear u)) i = 0
      rw [Coefficients.alpha_rescale,LinearMap.comp_apply]
      change ((c i)⁻¹ : Kˣ).val * a.toCoefficients.alpha _ i = 0
      rw [hi,mul_zero])).2
  rw [eval_rescale] at d
  exact d

end
end Length39.Four

#print axioms Length39.Four.supported_one
