module

public import PlaneCode344

@[expose] public section

/-! Two independent generic columns cannot support disjoint
nonzero first and second coefficient words. -/
namespace Rect33.Two
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable (a : Rect K I) (η θ : V K)

abbrev ambientRows (G : Set I) := a.rotate.rotate.toCoefficients.supportedTestImage G
abbrev absent (G : Set I) := coordinateOrthogonal (ambientRows a G)

theorem rows_meet (G : Set I) (D : M4 K) (dn : D ≠ 0)
    (supp : ∀ i ∉ G, a.toCoefficients.beta D i = 0)
    (zero : D *ᵥ η = 0) :
    ∃ d ∈ ambientRows a G, d ≠ 0 ∧ d ⬝ᵥ η = 0 := by
  have n : D.vecMulLinear.range ≠ ⊥ := by
    intro e
    apply dn
    apply rowLinearEquiv.injective
    rw [rowLinearEquiv_apply,map_zero]
    exact LinearMap.range_eq_bot.mp e
  obtain ⟨_,⟨x,rfl⟩,xn⟩ := D.vecMulLinear.range.ne_bot_iff.mp n
  have hd : D ∈ a.rotate.rotate.toCoefficients.supportedTests G :=
    (Coefficients.mem_supportedTests _ _ _).mpr supp
  refine ⟨D.vecMulLinear x,?_,xn,?_⟩
  · exact le_iSup (fun C : a.rotate.rotate.toCoefficients.supportedTests G =>
      C.val.vecMulLinear.range) ⟨D,hd⟩ ⟨x,rfl⟩
  rw [vecMulLinear_apply,← dotProduct_mulVec,zero,dotProduct_zero]

theorem absent_columns (G : Set I) (A : Test K)
    (off : ∀ i ∈ G, a.toCoefficients.alpha A i = 0)
    (u : Three K) : A *ᵥ u ∈ absent a G := by
  change ambientRows a G ≤ ((dotProductBilin K K).flip (A *ᵥ u)).ker
  apply iSup_le
  intro C
  have zero : C.val * A = 0 := by
    rw [a.exact_formula]
    apply Finset.sum_eq_zero
    intro i _
    change (a.toCoefficients.alpha A i * a.toCoefficients.beta C.val i) • a.W i = 0
    by_cases hi : i ∈ G
    · rw [off i hi,zero_mul,zero_smul]
    have z : a.toCoefficients.beta C.val i = 0 :=
      (Coefficients.mem_supportedTests _ _ _).mp C.property i hi
    rw [z,mul_zero,zero_smul]
  rintro _ ⟨x,rfl⟩
  change (x ᵥ* C.val) ⬝ᵥ (A *ᵥ u) = 0
  rw [dotProduct_mulVec,vecMul_vecMul,zero,vecMul_zero,zero_dotProduct]

theorem plane_nz
    (first_good : ∀ G, η ∈ absent a G → absent a G = ⊤)
    (second_good : ∀ G, θ ∈ absent a G ⊔ Submodule.span K {η} →
      absent a G ⊔ Submodule.span K {η} = ⊤) :
    ∀ x ∈ plane a η θ, ∀ b ∈ sharedB a η θ, x*b = 0 → x = 0 ∨ b = 0 := by
  intro x hx b hb he
  by_cases bz : b = 0
  · exact Or.inr bz
  left
  obtain ⟨D,hD,rfl⟩ := hb.1
  have dn : D ≠ 0 := fun e => bz (by rw [e,map_zero])
  let G := {i | a.toCoefficients.beta D i ≠ 0}
  obtain ⟨d,hd,ne,kills⟩ := rows_meet a η G D dn (fun _ h => not_not.mp h)
    ((beta_kills a η D).mp ⟨D,hD,rfl⟩)
  have out : η ∉ absent a G := by
    intro h
    obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ ne
    have p : v ∈ absent a G := by rw [first_good G h];exact Submodule.mem_top
    have z : d ⬝ᵥ v = 0 := p d hd
    exact zero_ne_one (z.symm.trans ((dotProduct_comm _ _).trans hv))
  have low : 2 ≤ finrank K (ambientRows a G) := by
    by_contra! small
    have eq := Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hd)
      (by rw [finrank_span_singleton ne];exact Nat.le_of_lt_succ small)
    apply out
    intro y hy
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (eq.ge hy)
    change (c • d) ⬝ᵥ η = 0
    rw [smul_dotProduct,kills,smul_zero]
  have next : θ ∉ absent a G ⊔ Submodule.span K {η} := by
    intro h
    have cap := up_one (absent a G) η
    rw [second_good G h,finrank_top,show finrank K (V K) = 4 by simp [V],
      absent,finrank_coordinateOrthogonal,Fintype.card_fin] at cap
    omega
  obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
  let A := vecMulVec η u + vecMulVec θ v
  have eq : a.toCoefficients.alpha A = rectWord a η u + rectWord a θ v := map_add _ _ _
  have off (i : I) (hi : i ∈ G) : a.toCoefficients.alpha A i = 0 := by
    rw [eq]
    exact (mul_eq_zero.mp (congrFun he i)).resolve_right hi
  have all (p : Three K) : A *ᵥ p = 0 := by
    apply transverse η θ _ out next _ (absent_columns a G A off p)
    rw [show A = vecMulVec η u + vecMulVec θ v from rfl,add_mulVec,vecMulVec_mulVec,
      vecMulVec_mulVec,op_smul_eq_smul,op_smul_eq_smul]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩))
  have zero : A = 0 := by
    ext i j
    simpa using congrFun (all (Pi.single j 1)) i
  rw [← eq,zero,map_zero]

end
end Rect33.Two

#print axioms Rect33.Two.plane_nz

