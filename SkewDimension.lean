module

public import FourRequired

@[expose] public section

/-! One injective linear combination of the two row projections
controls the dimension of the skew constraint. -/
namespace Square39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K : Type*} [Field K]

open Rank38
variable (G : Submodule K (V K × V K))

theorem skew_dimension (x y : V K) (xn : x ≠ 0) (out : y ∉ Submodule.span K {x})
    (c d : K) (h : ∀ p : G, c • p.val.1 + d • p.val.2 = 0 → p = 0) :
    finrank K G ≤ 4 ∧ finrank K (skew G x y).ker ≤ 3 * finrank K G := by
  let f : G →ₗ[K] V K := c • ((LinearMap.fst K (V K) (V K)).comp G.subtype) +
    d • ((LinearMap.snd K (V K) (V K)).comp G.subtype)
  have inj : Function.Injective f := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h)
  have other : x ∉ Submodule.span K {y} := by
    rintro hx
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp hx
    have bn : b ≠ 0 := fun he => xn (by rw [← hb,he,zero_smul])
    exact out (Submodule.mem_span_singleton.mpr ⟨b⁻¹,by rw [← hb,inv_smul_smul₀ bn]⟩)
  obtain ⟨φ,hφ,hx⟩ := Submodule.exists_le_ker_of_notMem out
  obtain ⟨ψ,hψ,hy⟩ := Submodule.exists_le_ker_of_notMem other
  have hz : φ x = 0 := hx (Submodule.subset_span (Set.mem_singleton x))
  have hw : ψ y = 0 := hy (Submodule.subset_span (Set.mem_singleton y))
  have sub : f.range ≤ (skew G x y).range := by
    rintro _ ⟨z,rfl⟩
    change c • z.val.1 + d • z.val.2 ∈ (skew G x y).range
    apply Submodule.add_mem
    · apply Submodule.smul_mem
      refine ⟨φ.smulRight (-(φ y)⁻¹ • z),?_⟩
      change (φ x • -(φ y)⁻¹ • z).val.2 - (φ y • -(φ y)⁻¹ • z).val.1 = z.val.1
      rw [hz,zero_smul,smul_smul,mul_neg,mul_inv_cancel₀ hφ,neg_smul,one_smul]
      simp
    · apply Submodule.smul_mem
      refine ⟨ψ.smulRight ((ψ x)⁻¹ • z),?_⟩
      change (ψ x • (ψ x)⁻¹ • z).val.2 - (ψ y • (ψ x)⁻¹ • z).val.1 = z.val.2
      rw [hw,zero_smul,smul_smul,mul_inv_cancel₀ hψ,one_smul]
      simp
  have hb := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj inj] at hb
  have ht := LinearMap.finrank_range_add_finrank_ker (K := K) (V := V K →ₗ[K] G)
    (V₂ := V K) (skew G x y)
  rw [Module.finrank_linearMap,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at ht
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  rw [show finrank K (V K) = 4 by simp [V]] at dim
  omega

end
end Square39
