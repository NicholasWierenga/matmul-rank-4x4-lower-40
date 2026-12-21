module

public import PlaneCode344

@[expose] public section

/-! Interchanging the two first directions. A conductor word
whose first products are killed by both columns also gives words
in the dual kernel after multiplication by the second direction. -/
namespace Rect33.Two
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable (a : Rect K I) (η θ : V K)

theorem exchange (v w : Three K) (z : I → K) :
    dualTest a η (rectWord a θ v * z) w =
      dualTest a θ (rectWord a η w * z) v := by
  change rowLinearEquiv (gammaOut a (rectWord a η w * (rectWord a θ v * z))) =
    rowLinearEquiv (gammaOut a (rectWord a θ v * (rectWord a η w * z)))
  rw [mul_left_comm]

theorem theta_silent (z : I → K) (hz : z ∈ quiet a η θ) (v : Three K) :
    rectWord a θ v * z ∈ silent a η := by
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro w
  have hy : rectWord a η w * z ∈ sharedB a η θ := mem_conductor.mp hz _ ⟨w,rfl⟩
  have h := LinearMap.mem_ker.mp (silent_le a θ hy.2)
  rw [exchange,h]
  rfl

theorem plane_silent : plane a η θ * quiet a η θ ≤ silent a η := by
  apply Submodule.mul_le.mpr
  intro x hx y hy
  obtain ⟨r,hr,s,hs,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨v,rfl⟩ := hs
  rw [add_mul]
  exact Submodule.add_mem _ (silent_le a η ((mem_conductor.mp hy _ hr).1))
    (theta_silent a η θ y hy v)

theorem beta_diagonal (B : M4 K) :
    dualTest a θ (a.toCoefficients.beta B) = diagonal K (B *ᵥ θ) := by
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro x
  rw [from_beta,dotProduct_comm]
  rfl

theorem shared_diagonal (hη : η ≠ 0) (out : θ ∉ Submodule.span K {η}) :
    (rectB a η).map (dualTest a θ) = (diagonal K).range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_,⟨B,_,rfl⟩,rfl⟩
    exact ⟨_,(beta_diagonal a θ B).symm⟩
  rintro _ ⟨s,rfl⟩
  obtain ⟨_,x,_,_,p,q⟩ := two_coordinates η θ hη out
  have hx := (dotProduct_comm x η).trans p
  have hy := (dotProduct_comm x θ).trans q
  refine ⟨_,test_rect a η s x hx,?_⟩
  rw [beta_diagonal,vecMulVec_mulVec,op_smul_eq_smul,hy,one_smul]

theorem quiet_nz
    (activeM : ∀ i, active (first a η) i)
    (nz : ∀ x ∈ plane a η θ, ∀ b ∈ sharedB a η θ, x*b = 0 → x = 0 ∨ b = 0) :
    ∀ x ∈ plane a η θ, ∀ y ∈ quiet a η θ, x*y = 0 → x = 0 ∨ y = 0 := by
  intro x hx y hy eq
  by_cases xn : x = 0
  · exact Or.inl xn
  right
  funext i
  obtain ⟨m,hm,ne⟩ := activeM i
  have e := (nz x hx (m*y) (mem_conductor.mp hy _ hm)
    (by rw [mul_left_comm,eq,mul_zero])).resolve_left xn
  have zero : m i * y i = 0 := congrFun e i
  exact (mul_eq_zero.mp zero).resolve_left ne

end
end Rect33.Two

#print axioms Rect33.Two.plane_silent
#print axioms Rect33.Two.shared_diagonal
#print axioms Rect33.Two.quiet_nz

