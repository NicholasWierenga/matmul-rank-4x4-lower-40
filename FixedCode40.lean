module

public import AmpleCut40
public import KernelLift40

@[expose] public section

/-! The part of the second space annihilated by a common row space,
and the product budget obtained by pairing it with projected tests. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K) (S : Submodule K (V K))

abbrev codeMatrices : Submodule K (M4 K) :=
  matricesInto (S:=Fin 4) (coordinateHyperplane η) ⊓ ⨅ s : S, (vecMulBilin K K s.val).ker

abbrev fixedCode := (codeMatrices η S).map a.toCoefficients.beta

theorem code_sub : fixedCode a η S ≤ B0 a η := Submodule.map_mono inf_le_left

theorem code_dim (hn : η ≠ 0) : finrank K (fixedCode a η S) = 3 * (4 - finrank K S) := by
  let F := coordinateHyperplane η
  let T := matricesInto (S:=Fin 4) F
  let E : T →ₗ[K] S →ₗ[K] F :=
    { toFun := fun B => (B.val.vecMulLinear.domRestrict S).codRestrict F
        (fun x => (mem_matricesInto F _).mp B.property ⟨x.val,rfl⟩)
      map_add' := by
        intro B C
        apply LinearMap.ext
        intro x
        exact Subtype.ext (vecMul_add B.val C.val x.val)
      map_smul' := by
        intro c B
        apply LinearMap.ext
        intro x
        exact Subtype.ext (vecMul_smul x.val c B.val) }
  have eq : E.ker.map T.subtype = codeMatrices η S := by
    ext B
    constructor
    · rintro ⟨C,hc,rfl⟩
      refine ⟨C.property,(Submodule.mem_iInf _).mpr ?_⟩
      intro x
      exact congrArg Subtype.val (DFunLike.congr_fun (LinearMap.mem_ker.mp hc) x)
    · rintro ⟨h,hx⟩
      refine ⟨⟨B,h⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
      apply LinearMap.ext
      intro s
      exact Subtype.ext ((Submodule.mem_iInf _).mp hx s)
  have sur : Function.Surjective E := by
    intro p
    obtain ⟨q,hq⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
    let B := rowLinearEquiv.symm (F.subtype.comp (p.comp q))
    have ev (x : V K) : x ᵥ* B = (p (q x)).val := by
      have e := DFunLike.congr_fun (rowLinearEquiv.apply_symm_apply (F.subtype.comp (p.comp q))) x
      rw [rowLinearEquiv_apply,Matrix.vecMulLinear_apply] at e
      exact e
    have mem : B ∈ T := by
      apply (mem_matricesInto F _).mpr
      rintro _ ⟨x,rfl⟩
      rw [vecMulLinear_apply,ev]
      exact Submodule.coe_mem _
    refine ⟨⟨B,mem⟩,?_⟩
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    change s.val ᵥ* B = (p s).val
    rw [ev,show q s.val = s from DFunLike.congr_fun hq s]
  have d := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=↥T) (V₂:=S →ₗ[K] F) E
  have df : finrank K F = 3 := Nat.add_right_cancel (hyper_dim _ hn)
  have dt : finrank K T = 12 := by unfold T;rw [finrank_matricesInto,df,Fintype.card_fin]
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_linearMap,dt,df] at d
  rw [fixedCode,← (Submodule.equivMapOfInjective _ a.beta_injective _).finrank_eq,
    ← eq,Submodule.finrank_map_subtype_eq]
  omega

omit [Fintype I] in
theorem outer_mem (s : V K) (h : s ∈ coordinateOrthogonal S)
    (z : V K) (hz : z ∈ coordinateHyperplane η) :
    vecMulVec s z ∈ codeMatrices η S := by
  refine ⟨(mem_matricesInto _ _).mpr ?_,(Submodule.mem_iInf _).mpr ?_⟩
  · rintro _ ⟨x,rfl⟩
    rw [vecMulLinear_apply,vecMul_vecMulVec]
    exact Submodule.smul_mem _ _ hz
  intro x
  change x.val ᵥ* vecMulVec s z = 0
  rw [vecMul_vecMulVec,show x.val ⬝ᵥ s = 0 from h x.val x.property,zero_smul]

end
end Length39.Small

#print axioms Length39.Small.code_dim
