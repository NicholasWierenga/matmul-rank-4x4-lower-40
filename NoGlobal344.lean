module

public import GlobalSix344
public import CodeSwap344

@[expose] public section

/-! A global conic would force seven shifted tests to fit inside
the four-dimensional joint symmetrizer. -/
namespace Rect33.Low.Six
open Matrix Module MMRank Projection44 Rank344 Rank39 Rank38 Square39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] {a : Rect K I} {η : V K}
local instance : AddCommGroup (coordinateHyperplane η) :=
  Submodule.addCommGroup (R:=K) (M:=V K) _
local instance : AddCommGroup (Z a η) :=
  Submodule.addCommGroup (R:=K) (M:=I → K) _
open Rect33.Orbit
namespace Chart
variable (h : Chart a η)

open Conic

theorem readX : rectWord a η h.t.q = rectWord a η h.t.p * h.labelX := by
  funext i
  rw [Pi.mul_apply,mul_comm]
  exact (div_mul_cancel₀ _ (h.live i)).symm

theorem readY (all : ∀ i, h.onConic i) :
    rectWord a η h.t.r = rectWord a η h.t.q * h.labelX := by
  rw [h.readX]
  funext i
  rw [Pi.mul_apply,Pi.mul_apply,mul_assoc,← sq,← show h.labelY i = _ from all i,mul_comm]
  exact (div_mul_cancel₀ _ (h.live i)).symm

variable [IsAlgClosed K]

theorem small_prior (all : ∀ i, h.onConic i) :
    finrank K (prior a.toCoefficients.gamma.range h.labelX) ≤ 4 := by
  have sub : prior a.toCoefficients.gamma.range h.labelX ≤ (Rank344.H a η).map (asWord a) := by
    rintro _ ⟨⟨C,rfl⟩,D,eq⟩
    change a.toCoefficients.gamma D = h.labelX * a.toCoefficients.gamma C at eq
    refine ⟨rowLinearEquiv C,?_,?_⟩
    · rw [complete h.frame]
      apply triple_sym h.t C D h.frame.n
      · rw [h.readX,eq,mul_assoc]
      rw [h.readY all,eq,mul_assoc]
    change a.toCoefficients.gamma (rowLinearEquiv.symm (rowLinearEquiv C)) = _
    rw [LinearEquiv.symm_apply_apply]
  have le := (Submodule.finrank_mono sub).trans (Submodule.finrank_map_le _ _)
  rwa [Rank344.dim_H,h.frame.he] at le

theorem no_global (hr : Fintype.card I = 32) (all : ∀ i, h.onConic i) : False := by
  have mem (x : Three K) : rectWord a η x ∈ M a η := by
    rw [← rectWord_range _ _ h.frame.n.nonzero]
    exact ⟨x,rfl⟩
  have d : finrank K a.toCoefficients.gamma.range = 12 := by
    rw [LinearMap.finrank_range_of_inj a.gamma_injective]
    simp [Module.finrank_matrix]
  have hi : 7 ≤ finrank K (prior a.toCoefficients.gamma.range h.labelX) := by
    apply seven (M a η) _ (rectB a η) (rectWord a η h.t.p) _ hr d
      (rectB_size a η h.frame.n.nonzero) (a.restricted_product_le_orthogonal _) h.frame.hz
      (mem _) _ _ h.live
    · intro m hm
      rw [← rectWord_range _ _ h.frame.n.nonzero] at hm
      obtain ⟨x,rfl⟩ := hm
      obtain ⟨i,j,k,rfl⟩ := h.t.span x
      refine ⟨i,j,k,?_⟩
      rw [map_add,map_add,map_smul,map_smul,map_smul,h.readY all,h.readX]
    · rw [← h.readX]
      exact mem _
    rw [← h.readX,← h.readY all]
    exact mem _
  have lo := h.small_prior all
  omega

theorem two_pre [CharZero K] (hr : Fintype.card I = 32) (nz : ∀ i, a.V i ≠ 0) :
    finrank K h.R ≤ 2 := by
  have le := h.Rdim
  by_contra! large
  exact h.no_global hr (h.global_conic (by omega) nz)

end Chart
end
end Rect33.Low.Six
#print axioms Rect33.Low.Six.Chart.two_pre
