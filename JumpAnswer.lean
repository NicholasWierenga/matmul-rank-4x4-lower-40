module

public import OneJump

@[expose] public section

/-! The row answer obstruction for a jump of one. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last
variable {v : V K}

open High39.Last.Setting

namespace Jump
variable [Infinite K] (A : Jump a η S n v) (lo : 6 ≤ n)
include A lo
theorem answer_bound (hf : f ∈ S) (zero : f ⬝ᵥ r = 0) :
    finrank K ((answer a η r).domRestrict (lifted a η S v)).range ≤ 3 := by
  let L := lifted a η S v
  let T := (answer a η r).domRestrict L
  have big : B0 a η < T.ker.map L.subtype := by
    have le : B0 a η ≤ T.ker.map L.subtype := by
      intro x hx
      exact ⟨⟨x,base_in hx⟩,quiet_iff.mp (base_quiet A.window.prep hx) r,rfl⟩
    apply lt_of_le_not_ge le
    intro back
    have empty : values (globalDefect a η) v f = ⊥ := by
      apply eq_bot_iff.mpr
      rintro _ ⟨z,hz,rfl⟩
      have sub : words a η v * z ∈ B0 a η :=
        back ⟨⟨_,lift_in hf hz⟩,kill A.window.prep hz v r zero,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).mpr sub
    have d := A.band.values_dim f hf
    rw [empty,finrank_bot] at d
    contradiction
  have lower := Submodule.finrank_lt_finrank_of_lt big
  rw [b_dim _ _ A.window.prep.hη,Submodule.finrank_map_subtype_eq] at lower
  have eq := T.finrank_range_add_finrank_ker
  have cap : finrank K L ≤ 12 + finrank K (defects a η S v) := A.upper
  have d := A.four lo
  change finrank K T.range ≤ 3
  omega

theorem obstruction (hf : f ∈ S) (zero : f ⬝ᵥ r = 0) (rn : r ≠ 0)
    (cover : ∀ B : M4 K, ∃ x ∈ lifted a η S v, answer a η r x = answer a η r (a.toCoefficients.beta B)) :
    False := by
  let D : V K →ₗ[K] M4 K := (vecMulVecBilin K K).flip r
  have inj : Function.Injective D := (injective_iff_map_eq_zero D).mpr
    (fun x h => ((outerProduct_eq_zero_iff x r).mp h).resolve_right rn)
  have sub : D.range ≤ ((answer a η r).domRestrict (lifted a η S v)).range := by
    rintro _ ⟨y,rfl⟩
    obtain ⟨g,hg⟩ := exists_dotProduct_eq_one _ A.window.prep.hη
    obtain ⟨x,hx,e⟩ := cover (vecMulVec y g)
    refine ⟨⟨x,hx⟩,?_⟩
    change answer a η r x = vecMulVec y r
    rw [e]
    change gammaOut a (a.toCoefficients.alpha (vecMulVec η r) *
      a.toCoefficients.beta (vecMulVec y g)) = vecMulVec y r
    rw [gammaOut_mul,mul_vecMulVec,vecMulVec_mulVec,hg,op_smul_eq_smul,one_smul]
  have bad := (Submodule.finrank_mono sub).trans (A.answer_bound lo hf zero)
  rw [LinearMap.finrank_range_of_inj inj,show finrank K (V K) = 4 by simp [V]] at bad
  contradiction


end Jump
end
end Length39
