module

public import TwoSections40

@[expose] public section

/-! One common corrected column would force the conductor of a two-dimensional extension of the eight-dimensional core to have dimension at least eight. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


namespace Twins

variable {b : V K} (P : Twins a η)

theorem pair_target_small (hn : η ≠ 0) (out : b ∉ Submodule.span K {η}) :
    finrank K (pairTarget a η b) ≤ 8 := by
  obtain ⟨x,hx,xe⟩ := unit_separate b η out
  have strict : pairRows η b < coordinateHyperplane η := by
    apply lt_of_le_not_ge inf_le_left
    intro back
    have h : b ⬝ᵥ x = 0 := (back ((dotProduct_comm η x).trans xe)).2
    exact zero_ne_one (h.symm.trans ((dotProduct_comm _ _).trans hx))
  have lo := Submodule.finrank_lt_finrank_of_lt strict
  have h := hyper_dim η hn
  rw [pairTarget,a.finrank_betaInto,Fintype.card_fin]
  omega

theorem short_two_extra (B : Submodule K (I → K)) (y z : I → K) :
    finrank K (B ⊔ (Submodule.span K {y} ⊔ Submodule.span K {z}) : Submodule K (I → K))
      ≤ finrank K B + 2 := by
  have d := Submodule.finrank_sup_add_finrank_inf_eq B (Submodule.span K {y} ⊔ Submodule.span K {z})
  have e := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K {y}) (Submodule.span K {z})
  have one (w : I → K) : finrank K (Submodule.span K {w}) ≤ 1 := by
    by_cases h : w = 0
    · rw [Submodule.span_singleton_eq_bot.mpr h,finrank_bot];decide
    rw [finrank_span_singleton h]
  have hy := one y
  have hz := one z
  omega

theorem no_correction (small : finrank K (fullMaps a η) ≤ 2)
    (out : b ∉ Submodule.span K {η}) (s t : V K)
    (hs : P.C.Corrected b s) (ht : P.D.Corrected b t) : False := by
  obtain ⟨y,hy,ys⟩ := column_lift out P.C.q s
  obtain ⟨z,hz,zt⟩ := column_lift out P.D.q t
  let B := pairTarget a η b
  let L := B ⊔ (Submodule.span K {y} ⊔ Submodule.span K {z})
  let M := Rank344.M a η
  let D := conductor L M
  let T := P.measure b s t
  have inc : T.ker.map P.join ≤ D := by
    rintro _ ⟨w,hw,rfl⟩
    apply mem_conductor.mpr
    rintro _ ⟨A,hA,rfl⟩
    obtain ⟨u,hu⟩ := hyperplaneInput_surjective η P.prep.hη ⟨A,hA⟩
    rw [← show (hyperplaneInput η u).val = A from congrArg Subtype.val hu]
    let r₁ := w.1.2 ⬝ᵥ u
    let r₂ := w.2 ⬝ᵥ u
    let x := words a η u * P.join w
    have sub : x - (r₁ • y + r₂ • z) ∈ B0 a η := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change (B0 a η).mkQ (x - (r₁ • y + r₂ • z)) = 0
      unfold x r₁ r₂
      rw [map_sub,map_add,map_smul,map_smul,hy,hz,P.law,sub_self]
    have pair : x - (r₁ • y + r₂ • z) ∈ B := by
      apply both_mem _ sub
      intro F hF
      have e := congrArg a.toCoefficients.beta.leftInverse hF
      rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr a.beta_injective),
        map_sub,map_add,map_smul,map_smul] at e
      rw [e,sub_mulVec,add_mulVec,smul_mulVec,smul_mulVec,ys,zt]
      exact sub_eq_zero.mpr (P.measure_eq b s t w (LinearMap.mem_ker.mp hw) u)
    have extra : r₁ • y + r₂ • z ∈ Submodule.span K {y} ⊔ Submodule.span K {z} :=
      Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨r₁,rfl⟩))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨r₂,rfl⟩))
    change x ∈ L
    exact Submodule.mem_sup.mpr ⟨_,pair,_,extra,sub_add_cancel _ _⟩
  have low := Submodule.finrank_mono inc
  rw [← (Submodule.equivMapOfInjective _ P.injective _).finrank_eq] at low
  have rank : finrank K T.range ≤ 2 := (Submodule.finrank_mono (P.measure_small b s t hs ht)).trans small
  have dim := T.finrank_range_add_finrank_ker
  rw [P.ten] at dim
  have big : 8 ≤ finrank K D := by omega
  have near : finrank K L ≤ finrank K B + 2 := short_two_extra _ _ _
  have cap : finrank K B ≤ 8 := pair_target_small P.prep.hη out
  have tiny : Short M L := by
    apply short_of_near M L B le_sup_left near
    rintro m hm _ ⟨A,hA,rfl⟩
    apply P.prep.hnz m hm
    refine ⟨_,(mem_matricesInto _ _).mpr ?_,rfl⟩
    exact ((mem_matricesInto _ _).mp hA).trans inf_le_left
  have dm : finrank K M = 4 := by
    unfold M
    rw [Rank344.M,a.finrank_alphaOn,show finrank K (coordinateHyperplane η) = 3 from
      Nat.add_right_cancel (hyper_dim _ P.prep.hη),Fintype.card_fin]
  have bad : finrank K D ≤ 6 := small_conductor M L dm P.prep.h1 tiny (by
    change finrank K L ≤ finrank K D + 2
    omega)
  omega

end Twins

end
end Length39.Four

#print axioms Length39.Four.Twins.no_correction
