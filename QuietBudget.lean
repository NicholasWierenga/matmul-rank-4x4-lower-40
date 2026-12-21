module

public import OneValue

@[expose] public section

/-! Constancy of the defect line saves a dimension in the dual
physical budget. The axis flag would grow too much if the common
lift had a nonzero answer. -/
namespace High39.Last
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {v : V K}

namespace Setting
variable [Infinite K] (A : Setting a η S v)
include A

theorem quiet_of_one (one : finrank K (defects a η S v) = 1) :
    lifted a η S v ≤ quiet a η := by
  by_contra speaks
  let O := (⊥ : Submodule K (V K))
  have zero : finrank K O = 0 := by simp [O]
  obtain ⟨R,dr,more⟩ := A.axis_step speaks O (by omega)
  obtain ⟨P,dp,rp⟩ := A.axis_step speaks R (by omega)
  have base := Submodule.finrank_mono (along_base (S:=S) (v:=v) A.window.prep O)
  rw [b_dim _ _ A.window.prep.hη] at base
  have step₁ := Submodule.finrank_lt_finrank_of_lt more
  have step₂ := Submodule.finrank_lt_finrank_of_lt rp
  have cap := (Submodule.finrank_mono (show along a η S v P ≤ lifted a η S v from
    fun _ hx => hx.1)).trans A.upper
  omega

omit [Infinite K] in
theorem lift_large : 13 ≤ finrank K (lifted a η S v) := by
  have lt : B0 a η < lifted a η S v := by
    apply lt_of_le_not_ge base_in
    intro back
    obtain ⟨f,hf⟩ := A.window.live
    have empty : values (globalDefect a η) v f = ⊥ := by
      apply eq_bot_iff.mpr
      rintro _ ⟨z,hz,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).mpr (back (lift_in hf hz))
    have d := A.band.values_dim f hf
    rw [empty,finrank_bot] at d
    contradiction
  have low := Submodule.finrank_lt_finrank_of_lt lt
  rw [b_dim _ _ A.window.prep.hη] at low
  exact low

theorem budget25 (hr : Fintype.card I = 38) (one : finrank K (defects a η S v) = 1) :
    finrank K (dualTest a η).range ≤ 25 := by
  have sub : lifted a η S v ≤ (dualTest a η).ker := by
    intro z hz
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro x
    change rowLinearEquiv (answer a η u z) x = 0
    rw [quiet_iff.mp (A.quiet_of_one one hz) u,map_zero,LinearMap.zero_apply]
  have lo := A.lift_large.trans (Submodule.finrank_mono sub)
  have d := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=I → K) (V₂:=Double K) (dualTest a η)
  rw [Module.finrank_fintype_fun_eq_card,hr] at d
  omega

end Setting

theorem same_dual (c : I → Kˣ) : dualTest (a.rescale c) η = dualTest a η := by
  classical
  apply LinearMap.ext
  intro z
  have eq : ∑ i, z i • (Pi.single i 1 : I → K) = z := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← eq,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul]
  congr 1
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro b
  change readAt u b (dualTest (a.rescale c) η (Pi.single i 1)) =
    readAt u b (dualTest a η (Pi.single i 1))
  rw [atom,atom]
  change (a.toCoefficients.rescale c).alpha (vecMulVec η u) i •
    (b ᵥ* ((c i).val • a.W i)) = words a η u i • (b ᵥ* a.W i)
  rw [Coefficients.alpha_rescale,LinearMap.comp_apply,vecMul_smul]
  change (((c i)⁻¹ : Kˣ).val * words a η u i) • ((c i).val • (b ᵥ* a.W i)) = _
  rw [← mul_smul,mul_right_comm,Units.inv_mul,one_mul]

end
end High39.Last
