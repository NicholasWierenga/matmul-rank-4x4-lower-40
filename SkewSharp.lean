module

public import FiveRequired

@[expose] public section

/-! At three independent row pairs with everywhere-injective
evaluation, the skew constraint is onto the whole four-space. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

variable (G : Submodule K (V K × V K))

omit [Fintype I] in
theorem skew_sharp [IsAlgClosed K] (reg : NoPairZero G) (x y : V K)
    (xn : x ≠ 0) (out : y ∉ Submodule.span K {x}) :
    finrank K (skew G x y).ker ≤ 8 := by
  have lower := skew_bound G reg x y out
  have size := pair_dim _ reg
  by_cases dim : finrank K G = 3
  case neg => omega
  have other : x ∉ Submodule.span K {y} := by
    rintro hx
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp hx
    have bn : b ≠ 0 := fun he => xn (by rw [← hb,he,zero_smul])
    exact out (Submodule.mem_span_singleton.mpr ⟨b⁻¹,by rw [← hb,inv_smul_smul₀ bn]⟩)
  obtain ⟨φ,hφ,hx⟩ := Submodule.exists_le_ker_of_notMem out
  obtain ⟨ψ,hψ,hy⟩ := Submodule.exists_le_ker_of_notMem other
  have hz : φ x = 0 := hx (Submodule.subset_span (Set.mem_singleton x))
  have hw : ψ y = 0 := hy (Submodule.subset_span (Set.mem_singleton y))
  have top : (skew G x y).range = ⊤ := by
    have fst (z : G) : z.val.1 ∈ (skew G x y).range := by
      refine ⟨φ.smulRight (-(φ y)⁻¹ • z),?_⟩
      change (φ x • -(φ y)⁻¹ • z).val.2 - (φ y • -(φ y)⁻¹ • z).val.1 = z.val.1
      rw [hz,zero_smul,smul_smul,mul_neg,mul_inv_cancel₀ hφ,neg_smul,one_smul]
      simp
    have snd (z : G) : z.val.2 ∈ (skew G x y).range := by
      refine ⟨ψ.smulRight ((ψ x)⁻¹ • z),?_⟩
      change (ψ x • (ψ x)⁻¹ • z).val.2 - (ψ y • (ψ x)⁻¹ • z).val.1 = z.val.2
      rw [hw,zero_smul,smul_smul,mul_inv_cancel₀ hψ,one_smul]
      simp
    by_contra bad
    obtain ⟨r,_,hr⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr bad)
    obtain ⟨g,gn,hg⟩ := Submodule.exists_le_ker_of_notMem hr
    let p := (dotProductEquiv K (Fin 4)).symm g
    have eq (t : V K) : p ⬝ᵥ t = g t :=
      DFunLike.congr_fun ((dotProductEquiv K (Fin 4)).apply_symm_apply g) t
    have zero := pair_spans G reg dim p (fun z => (eq _).trans (hg (fst z)))
      (fun z => (eq _).trans (hg (snd z)))
    exact gn (by rw [← eq,zero,zero_dotProduct])
  have ht := LinearMap.finrank_range_add_finrank_ker (K := K) (V := V K →ₗ[K] G)
    (V₂ := V K) (skew G x y)
  rw [top,finrank_top,Module.finrank_linearMap,Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin,dim] at ht
  omega

end
end Five39
