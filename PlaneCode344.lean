module

public import HighBounds344

@[expose] public section

/-! The first and second word spaces for two independent columns. -/
namespace Rect33.Two
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable (a : Rect K I) (η θ : V K)

abbrev first := (rectWord a η).range
abbrev plane := first a η ⊔ first a θ
abbrev quiet := conductor (sharedB a η θ) (first a η)
abbrev silent := (dualTest a η).ker

theorem beta_kills (D : M4 K) :
    a.toCoefficients.beta D ∈ rectB a η ↔ D *ᵥ η = 0 := by
  constructor
  · rintro ⟨D',hD',e⟩
    have he := a.beta_injective e
    subst D'
    funext i
    have h : η ⬝ᵥ (Pi.single i 1 ᵥ* D) = 0 := (mem_matricesInto _ _).mp hD'
      ⟨Pi.single i 1,rfl⟩
    rwa [dotProduct_comm,← dotProduct_mulVec,single_dotProduct,one_mul] at h
  intro h
  refine ⟨D,(mem_matricesInto _ _).mpr ?_,rfl⟩
  rintro _ ⟨v,rfl⟩
  change η ⬝ᵥ (v ᵥ* D) = 0
  rw [dotProduct_comm,← dotProduct_mulVec,h,dotProduct_zero]

theorem beta_silent (D : M4 K) :
    a.toCoefficients.beta D ∈ silent a η ↔ a.toCoefficients.beta D ∈ rectB a η := by
  rw [beta_kills]
  constructor
  · intro h
    by_contra non
    obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ non
    obtain ⟨v,vn⟩ := exists_ne (0 : Three K)
    have zero := from_beta a η D v x
    rw [LinearMap.mem_ker.mp h,hx,one_smul] at zero
    exact vn zero.symm
  intro h
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro x
  rw [from_beta,h,dotProduct_zero,zero_smul]
  rfl

theorem silent_le : rectB a η ≤ silent a η := by
  rintro _ ⟨B,hB,rfl⟩
  exact (beta_silent _ _ _).mpr ⟨B,hB,rfl⟩

theorem no_collinear (hη : η ≠ 0) (outside : θ ∉ Submodule.span K {η})
    (u v : Three K) (eq : rectWord a η u = rectWord a θ v) : u = 0 ∧ v = 0 := by
  have e : vecMulVec η u = vecMulVec θ v := a.alpha_injective eq
  have vz : v = 0 := by
    by_contra non
    obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ non
    have h := congrArg (fun A : Test K => A *ᵥ x) e
    change vecMulVec η u *ᵥ x = vecMulVec θ v *ᵥ x at h
    rw [vecMulVec_mulVec,vecMulVec_mulVec,dotProduct_comm v,hx,
      op_smul_eq_smul,op_smul_eq_smul,one_smul] at h
    exact outside (Submodule.mem_span_singleton.mpr ⟨_,h⟩)
  rw [vz,map_zero] at eq
  exact ⟨rectWord_inj a η hη (eq.trans (map_zero _).symm),vz⟩

theorem first_size (hη : η ≠ 0) : finrank K (first a η) = 3 := by
  rw [first,LinearMap.finrank_range_of_inj (rectWord_inj a η hη)]
  simp [Three]

theorem plane_size (hη : η ≠ 0) (out : θ ∉ Submodule.span K {η}) :
    finrank K (plane a η θ) = 6 := by
  have nz : θ ≠ 0 := fun e => out (by rw [e];exact Submodule.zero_mem _)
  have eq : first a η ⊓ first a θ = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨u,rfl⟩,⟨v,e⟩⟩
    rw [(no_collinear a η θ hη out u v e.symm).1,map_zero]
    exact Submodule.zero_mem _
  have d := Submodule.finrank_sup_add_finrank_inf_eq (first a η) (first a θ)
  rw [eq,finrank_bot,add_zero,first_size _ _ hη,first_size _ _ nz] at d
  exact d

theorem common_size (hη : η ≠ 0) (out : θ ∉ Submodule.span K {η}) :
    finrank K (sharedB a η θ) = 8 := by
  have nz : θ ≠ 0 := fun e => out (by rw [e];exact Submodule.zero_mem _)
  let L := Submodule.span K {η} ⊔ Submodule.span K {θ}
  have d : 2 ≤ finrank K L := by
    have lt : Submodule.span K {η} < L := lt_of_le_of_ne le_sup_left (fun e =>
      out (e.ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))))
    have x := Submodule.finrank_lt_finrank_of_lt lt
    rwa [finrank_span_singleton hη] at x
  have sub : sharedB a η θ ≤ a.toCoefficients.betaInto (coordinateOrthogonal L) := by
    rintro _ ⟨⟨D,hD,rfl⟩,⟨B,hB,e⟩⟩
    have eq := a.beta_injective e
    subst B
    refine ⟨D,(mem_matricesInto _ _).mpr ?_,rfl⟩
    intro x hx
    change L ≤ ((dotProductBilin K K).flip x).ker
    exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
      ((mem_matricesInto _ _).mp hD hx)) ((Submodule.span_singleton_le_iff_mem _ _).mpr
      ((mem_matricesInto _ _).mp hB hx))
  have hi := Submodule.finrank_mono sub
  rw [a.finrank_betaInto,finrank_coordinateOrthogonal,Fintype.card_fin] at hi
  exact le_antisymm (hi.trans (Nat.mul_le_mul_left 4 (Nat.sub_le_sub_left d 4)))
    (common_dim a η θ hη nz)

end
end Rect33.Two

#print axioms Rect33.Two.plane_size
#print axioms Rect33.Two.common_size

