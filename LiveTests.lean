module

public import TestOverlap
public import TestEvaluation

@[expose] public section

/-! A live row rules out the possible overlapping diagonal. -/
namespace High39.Tests
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable (D : Submodule K (X →ₗ[K] V K)) (J : X →ₗ[K] V K)

theorem no_overlap (five : finrank K D = 5) (large : 3 ≤ finrank K X)
    (inj : Function.Injective J) (p : X) (atp : Function.Injective (Q D p)) :
    (pack D).range ⊓ (diag J).range = (⊥ : Submodule K (Space K X)) := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=X →ₗ[K] V K) _
  apply eq_bot_iff.mpr
  rintro _ ⟨⟨g,hg⟩,⟨s,rfl⟩⟩
  by_cases sn : s = 0
  · rw [sn,map_zero];exact Submodule.zero_mem _
  exfalso
  obtain ⟨b,bs⟩ := exists_dotProduct_eq_one _ sn
  let T := unpack D g
  have big : J.range ≤ T.range := by
    rintro _ ⟨u,rfl⟩
    exact ⟨Q D u b,by rw [show T = unpack D g from rfl,pair_value D J hg,bs,one_smul]⟩
  have ker : (coordinateHyperplane s).map (Q D p) ≤ T.ker := by
    rintro _ ⟨x,hx,rfl⟩
    apply LinearMap.mem_ker.mpr
    unfold T
    rw [pair_value D J hg,dotProduct_comm,show s ⬝ᵥ x = 0 from hx,zero_smul]
  have high := Submodule.finrank_mono big
  rw [LinearMap.finrank_range_of_inj inj] at high
  have low := Submodule.finrank_mono ker
  have dim := (Submodule.equivMapOfInjective _ atp (coordinateHyperplane s)).finrank_eq
  rw [← dim,show finrank K (coordinateHyperplane s) = 3 from
    Nat.add_right_cancel (hyper_dim _ sn)] at low
  have eq := T.finrank_range_add_finrank_ker
  rw [dual_size D five] at eq
  omega

theorem no_block (five : finrank K D = 5) (large : 3 ≤ finrank K X)
    (inj : Function.Injective J) (p : X) (np : J p ≠ 0)
    (W : Submodule K (Space K X)) (sub : both D J ≤ W) (cap : finrank K W ≤ 25)
    (full : ∀ b : V K, b ≠ 0 → finrank K (W.map (atPair p b)) = 4) :
    finrank K (both D J) = 24 := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=X →ₗ[K] V K) _
  let _ : AddCommGroup (Space K X) := LinearMap.addCommGroup
  have atp : Function.Injective (Q D p) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro b zero
    by_contra bn
    have cap' := blocked_bound D J W sub cap np zero
    rw [full b bn] at cap'
    have low := mixed_size D J five large inj p np
    omega
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (K:=K) (V:=Space K X)
    (pack D).range (diag J).range
  rw [no_overlap D J five large inj p atp,finrank_bot,LinearMap.finrank_range_of_inj (pack_inj D),
    LinearMap.finrank_range_of_inj (diag_inj J p np),
    show finrank K (Fin 4 → D) = 20 by simp [five,Module.finrank_pi_fintype],
    show finrank K (V K) = 4 by simp [V]] at eq
  exact Nat.add_right_cancel (show finrank K (both D J) + 0 = 24+0 from eq)

end
end High39.Tests
