module

public import FiveRequired

@[expose] public section

/-! Two labels cannot support a nonzero column core. At an
eigen-direction this makes the skew estimate strict. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)


theorem core_empty (G : Set I) (small : G.ncard ≤ 2) (r : V K)
    (mem : r ∈ groupCore a G) : r = 0 := by
  classical
  by_contra rn
  obtain ⟨s,hs⟩ := exists_dotProduct_eq_one _ rn
  let T : V K →ₗ[K] M4 K := vecMulVecBilin K K r
  have inj : Function.Injective T := by
    intro x y e
    have h : s ᵥ* vecMulVec r x = s ᵥ* vecMulVec r y := congrArg (fun A => s ᵥ* A) e
    rwa [vecMul_vecMulVec,vecMul_vecMulVec,hs,one_smul,one_smul] at h
  have sub : T.range ≤ Submodule.span K (a.U '' G) := by
    rintro _ ⟨x,rfl⟩
    exact mem x
  have h := (Submodule.finrank_mono sub).trans (finrank_span_le_card (R:=K) (a.U '' G))
  rw [LinearMap.finrank_range_of_inj inj,finrank_fintype_fun_eq_card,Fintype.card_fin,
    Set.toFinset_card,Set.fintypeCard_eq_ncard] at h
  have good := h.trans ((Set.ncard_image_le (s:=G) (f:=a.U)).trans small)
  omega

variable {G : Submodule K (V K × V K)} (p : G)

omit [Fintype I] in
theorem zero_intersection {H : Submodule K (V K →ₗ[K] G)}
    (X : Submodule K (V K)) (dim : finrank K X = 3)
    (R : Submodule K (V K →ₗ[K] G)) (le : R ≤ H)
    (inH : X.map (simpleRows p) ≤ H) (pn : p ≠ 0)
    (core : ∀ r, simpleRows p r ∈ R → r = 0) (hh : finrank K H ≤ 12) :
    finrank K R ≤ 9 := by
  let T := simpleRows p
  have size : finrank K (X.map T) = 3 := by
    rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj
      (show Function.Injective (T.domRestrict X) from fun _ _ e =>
        Subtype.ext (simple_injective p pn e))]
    exact dim
  have sub : X.map T ⊓ R = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨r,_,rfl⟩,hr⟩
    rw [core r hr,map_zero]
    exact Submodule.zero_mem _
  have lo := (Submodule.finrank_mono (sup_le inH le)).trans hh
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (K:=K) (V:=V K →ₗ[K] G) (X.map T) R
  rw [size,sub,finrank_bot] at eq
  change finrank K ↥(X.map T ⊔ R : Submodule K (V K →ₗ[K] G)) ≤ 12 at lo
  omega


end
end Five39
