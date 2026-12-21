module

public import RawCenter

@[expose] public section

/-! Identify the normalized and unnormalized second conductors. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)

variable (c : I → Kˣ)

theorem rescale_product (u : V K) (z : I → K) :
    words (a.rescale c) η u * coordinateScale c z = words a η u * z := by
  change (a.toCoefficients.rescale c).alpha (vecMulVec η u) * _ = _
  rw [Coefficients.alpha_rescale,LinearMap.comp_apply]
  funext i
  change (((c i)⁻¹ : Kˣ).val * words a η u i) * ((c i).val * z i) = words a η u i * z i
  rw [mul_mul_mul_comm]
  simp

theorem mem_rescaled (f : V K) (z : I → K) :
    coordinateScale c z ∈ atZ (a.rescale c) η f ↔ z ∈ atZ a η f := by
  rw [atZ_iff,atZ_iff]
  simp_rw [rescale_product]
  rfl

theorem dim_rescaled (f : V K) :
    finrank K (atZ (a.rescale c) η f) = finrank K (atZ a η f) := by
  have eq : atZ (a.rescale c) η f = (atZ a η f).map (coordinateScale c).toLinearMap := by
    ext x
    obtain ⟨z,rfl⟩ := (coordinateScale c).surjective x
    rw [mem_rescaled]
    exact ⟨fun h => ⟨z,h,rfl⟩,fun ⟨y,hy,he⟩ => (coordinateScale c).injective he ▸ hy⟩
  rw [eq,LinearEquiv.finrank_map_eq]

variable (f : V K) (J : Chart K) (R : Test K)

theorem projected_dimension (rd : Ready (a.rescale c) η J R f) (fn : f ≠ 0) :
    finrank K (Z3 (a.rescale c) η J) = finrank K (atZ a η f) := by
  rw [← atZ_chart _ _ _ fn J R rd.core.hR rd.hf,dim_rescaled]

theorem projected_bounds [IsAlgClosed K] (hr : Fintype.card I = 38) (h : Center a η f) :
    4 ≤ finrank K (atZ a η f) ∧ finrank K (atZ a η f) ≤ 9 := by
  obtain ⟨fn,c,J,R,_,rd,safe⟩ := h
  have lo := at_least_four _ _ _ _ _ rd hr
  have hi := common_limit _ _ _ _ rd.core safe (by omega) ⊥ (fun _ => bot_le)
  rw [finrank_bot] at hi
  rw [← projected_dimension _ _ _ _ _ _ rd fn]
  exact ⟨lo,by omega⟩

end
end Moving39
