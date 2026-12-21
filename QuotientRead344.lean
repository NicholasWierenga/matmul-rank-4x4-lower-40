module

public import Hidden344

@[expose] public section

/-! Killing the common row on the response leaves at least two
dimensions at each evaluation and at least three in the whole span. -/
namespace Rect33.Eighteen
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] {a : Rect K I} {η : V K}

theorem at_least_three [IsAlgClosed K] {X : Type*}
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    (C : Three K →ₗ[K] V K →ₗ[K] X)
    (b : V K) (bn : b ≠ 0) (kill : ∀ v, C v b = 0)
    (low : ∀ v, v ≠ 0 → 2 ≤ finrank K (C v).range) : 3 ≤ finrank K X := by
  obtain ⟨f,hf⟩ := exists_dotProduct_eq_one _ bn
  let H := coordinateHyperplane f
  have fn : f ≠ 0 := fun h => zero_ne_one (by rw [← hf,h,zero_dotProduct])
  have dh : finrank K H = 3 := by
    have d := hyper_dim f fn
    exact Nat.add_right_cancel (show finrank K H + 1 = 3+1 from d)
  let F := (C.flip.domRestrict H).flip
  by_contra! bad
  have sur (v) (vn : v ≠ 0) : Function.Surjective (F v) := by
    have onto := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
      (le_antisymm (C v).range.finrank_le ((show finrank K X ≤ 2 by omega).trans (low v vn))))
    intro x
    obtain ⟨w,rfl⟩ := onto x
    have mem : w - (f ⬝ᵥ w) • b ∈ H := by
      change f ⬝ᵥ (w - (f ⬝ᵥ w) • b) = 0
      rw [dotProduct_sub,dotProduct_smul,hf,smul_eq_mul,mul_one,sub_self]
    refine ⟨⟨_,mem⟩,?_⟩
    change C v (w - (f ⬝ᵥ w) • b) = C v w
    rw [map_sub,map_smul,kill,smul_zero,sub_zero]
  have cap := (all_onto F sur (dh.le.trans (by decide : 3 ≤ 4))).2 dh
  obtain ⟨v,vn⟩ := exists_ne (0 : Three K)
  exact Nat.not_succ_le_self 1 ((low v vn).trans ((C v).range.finrank_le.trans cap))

local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _

abbrev rowPart (a : Rect K I) (η b : V K) := ((normalizedRead a η).flip b).range

def quotientRead (a : Rect K I) (η b : V K) :
    Three K →ₗ[K] V K →ₗ[K] (planeValues a η ⧸ rowPart a η b) :=
  ((rowPart a η b).mkQ.compRight K).comp (normalizedRead a η)

variable {G : Set I} {b : V K}

theorem quotient_low (n : Normal a η) (hb : b ∈ a.toCoefficients.supportedTestImage G)
    (size : 4 ≤ finrank K (hidden a η G)) (v : Three K) (vn : v ≠ 0) :
    2 ≤ finrank K (quotientRead a η b v).range := by
  let L := (quotientRead a η b v).ker
  have sub : (hidden a η G).map (multiply a η v) ≤
      (Rank38.smallRows η L).map (a.betaOnLinearInto (coordinateHyperplane η)) := by
    rintro _ ⟨w,hw,rfl⟩
    let F := (realize a η w v).vecMulLinear.codRestrict (coordinateHyperplane η)
      (fun x => (mem_matricesInto _ _).mp (realize_mem _ _ w v) ⟨x,rfl⟩)
    refine ⟨F,?_,?_⟩
    · change F ∈ Rank38.smallRows η L
      rw [Rank38.smallRows,Submodule.mem_iInf]
      intro x
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      have mem : normalizedRead a η v x.val ∈ rowPart a η b := by
        have z : (rowPart a η b).mkQ (normalizedRead a η v x.val) = 0 := x.property
        simpa using z
      obtain ⟨r,hr⟩ := mem
      have eq : response a η r b = response a η v x.val := congrArg Subtype.val hr
      change response a η v x.val w = 0
      rw [← eq,hidden_zero hb w hw r]
    have eq : (coordinateHyperplane η).subtype.comp F = rowLinearEquiv (realize a η w v) := by
      rw [rowLinearEquiv_apply];rfl
    change a.toCoefficients.beta (rowLinearEquiv.symm ((coordinateHyperplane η).subtype.comp F)) = _
    rw [eq,LinearEquiv.symm_apply_apply]
    exact beta_realize a η w v
  have hi := (Submodule.finrank_mono sub).trans
    ((Submodule.finrank_map_le _ _).trans (Rank38.smallRows_dim η n.nonzero L))
  rw [← (Submodule.equivMapOfInjective _ (multiply_inj n v vn) _).finrank_eq] at hi
  have dim := (quotientRead a η b v).finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at dim
  unfold L at hi
  omega

end
end Rect33.Eighteen

#print axioms Rect33.Eighteen.quotient_low

