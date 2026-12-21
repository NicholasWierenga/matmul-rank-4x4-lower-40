module

public import ResponseRows

@[expose] public section

/-! Vanishing on every matrix read at a row forces the entire
middle coefficient into the response kernel there. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

omit [Fintype I] in
theorem factor_through {X Y Z : Type*} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    (Q : X →ₗ[K] Y) (T : X →ₗ[K] Z) (le : Q.ker ≤ T.ker) :
    ∃ F : Y →ₗ[K] Z, T = F.comp Q := by
  obtain ⟨R,hR⟩ := Q.rangeRestrict.exists_rightInverse_of_surjective Q.range_rangeRestrict
  obtain ⟨F,hF⟩ := (T.comp R).exists_extend
  refine ⟨F,LinearMap.ext (fun x => ?_)⟩
  have e : F (Q x) = T (R (Q.rangeRestrict x)) := DFunLike.congr_fun hF (Q.rangeRestrict x)
  rw [LinearMap.comp_apply,e,← sub_eq_zero,← map_sub]
  apply LinearMap.mem_ker.mp
  apply le
  rw [LinearMap.mem_ker,map_sub]
  exact sub_eq_zero.mpr (congrArg Subtype.val (DFunLike.congr_fun hR (Q.rangeRestrict x))).symm

theorem missing_at (prep : Prepared a η) (lo : 4 ≤ finrank K (fullZ a η))
    (v : V K) (i : I) (zero : ∀ F : Read a η, a.toCoefficients.beta (matrix a η F v) i = 0) :
    (a.V i).vecMulLinear.range ≤ (response a η v).ker := by
  by_cases vn : v = 0
  · rw [vn,map_zero,LinearMap.ker_zero]
    exact le_top
  have dim : finrank K (response a η v).ker ≤ 2 := by
    have r := response_two prep lo v vn
    have e := (response a η v).finrank_range_add_finrank_ker
    rw [show finrank K (V K) = 4 by simp [V]] at e
    omega
  apply (mem_matricesInto _ _).mp
  apply missing_rows a η prep.hη prep.hreg _ dim i
  rintro ⟨_,⟨T,hT,rfl⟩,hn⟩
  have le : (response a η v).ker ≤ T.ker := by
    change T ∈ smallRows η (response a η v).ker at hT
    rw [smallRows,Submodule.mem_iInf] at hT
    exact fun p hp => hT ⟨p,hp⟩
  obtain ⟨F,rfl⟩ := factor_through _ _ le
  exact hn (zero F)

end
end High39
