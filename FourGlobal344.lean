module

public import FourSecond344

@[expose] public section

namespace Rect33.Low.Four
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}


namespace Chart
variable (c : Chart a η)

def param (i : I) := c.Y i / c.X i

theorem times (i : I) : c.param i * c.X i = c.Y i := div_mul_cancel₀ _ (c.live i)

theorem times' (i : I) (hi : c.quad i = 0) : c.param i * c.Y i = c.Z' i := by
  apply mul_left_cancel₀ (c.live i)
  change c.X i * _ = c.X i * _
  change c.X i*c.Z' i - c.Y i*c.Y i = 0 at hi
  rw [← mul_assoc,mul_comm (c.X i),c.times,sub_eq_zero.mp hi]

open Conic

theorem off [IsAlgClosed K] : ∃ i, c.quad i ≠ 0 := by
  by_contra! all
  let N := a.toCoefficients.gamma.range
  let Y := rectB a η
  have v : c.Y = c.X * c.param  := by funext i; rw [Pi.mul_apply,mul_comm,c.times]
  have w : c.Z' = c.Y * c.param :=
    by funext i; rw [Pi.mul_apply,mul_comm,c.times' i (all i)]
  have sub : prior N c.param ≤ (Rank344.H a η).map (asWord a) := by
    rintro _ ⟨⟨C,rfl⟩,D,eq⟩
    change a.toCoefficients.gamma D = c.param * a.toCoefficients.gamma C at eq
    refine ⟨rowLinearEquiv C,?_,?_⟩
    · refine ⟨C,c.G_eq.ge (inG ?_),rfl⟩
      apply triple_sym c.t C D c.h.n
      · change c.Y * _ = c.X * _
        rw [v,eq,mul_assoc]
      change c.Z' * _ = c.Y * _
      rw [w,eq,mul_assoc]
    change a.toCoefficients.gamma (rowLinearEquiv.symm (rowLinearEquiv C)) = _
    rw [LinearEquiv.symm_apply_apply]
  have lo := (Submodule.finrank_mono sub).trans (Submodule.finrank_map_le _ _)
  rw [Rank344.dim_H,c.h.he] at lo
  have p : c.X ∈ M a η := mem _
  have q : c.X*c.param ∈ M a η := v ▸ (show c.Y ∈ M a η from mem _)
  have r : c.X*c.param*c.param ∈ M a η := by rw [← v,← w];exact mem _
  have span (m : I → K) (hm : m ∈ M a η) : ∃ x y z : K,
      m = x • c.X + y • (c.X*c.param) + z • (c.X*c.param*c.param) := by
    rw [← rectWord_range _ _ c.h.n.nonzero] at hm
    obtain ⟨x,rfl⟩ := hm
    obtain ⟨i,j,k,rfl⟩ := c.t.span x
    exact ⟨i,j,k,by rw [map_add,map_add,map_smul,map_smul,map_smul,← v,← w]⟩
  have h := Submodule.finrank_mono
    (both_into (M a η) N Y c.X c.param (a.restricted_product_le_orthogonal _) p q r)
  rw [← (Submodule.equivMapOfInjective _ (coord_inj c.X c.live) _).finrank_eq,
    finrank_coordinateOrthogonal,c.h.hr] at h
  have z := Submodule.finrank_mono (prior2_into (M a η) Y c.X c.param c.live span)
  rw [← (Submodule.equivMapOfInjective _ (coord_inj c.X⁻¹ (fun i => inv_ne_zero (c.live i))) _).finrank_eq] at z
  change _ ≤ finrank K (Z a η) at z
  rw [c.h.hz] at z
  have d := overlap Y c.param
  have t := count Y c.param
  have u := count N c.param
  have dy : finrank K Y = 12 := rectB_size _ _ c.h.n.nonzero
  have dn : finrank K N = 12 := by
    unfold N
    rw [LinearMap.finrank_range_of_inj a.gamma_injective]
    simp [Module.finrank_matrix]
  omega

end Chart

end
end Rect33.Low.Four
#print axioms Rect33.Low.Four.Chart.off

