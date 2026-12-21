module

public import OpenLine

@[expose] public section

/-! Upper bounds on kernel dimensions persist away from finitely
many exceptional parameters along each line. -/
namespace Moving39
open Module
noncomputable section
variable {K X Y U : Type*} [Field K] [AddCommGroup X] [Module K X]
  [FiniteDimensional K X] [AddCommGroup Y] [Module K Y] [AddCommGroup U] [Module K U]

theorem kernel_open (T : U →ₗ[K] X →ₗ[K] Y) (n : ℕ) :
    OpenLine K {u : U | finrank K (T u).ker ≤ n} := by
  intro u hu v
  change finrank K (T u).ker ≤ n at hu
  have inj : Function.Injective (fun t : K => -t⁻¹) :=
    fun _ _ e => inv_injective (neg_injective e)
  have fin := (Rank38.finite_drop (T u) (T v)).preimage inj.injOn
  apply (fin.insert 0).subset
  intro t ht
  by_cases tn : t = 0
  · exact Or.inl tn
  right
  change finrank K (T v - (-t⁻¹) • T u).range < finrank K (T u).range
  have eq : (T (u+t • v)).ker = (T v - (-t⁻¹) • T u).ker := by
    have h : T (u+t • v) = t • (T v - (-t⁻¹) • T u) := by
      rw [map_add,map_smul,neg_smul,sub_neg_eq_add,smul_add,smul_inv_smul₀ tn,add_comm]
    rw [h]
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker,LinearMap.smul_apply]
    exact smul_eq_zero.trans (or_iff_right tn)
  change ¬finrank K (T (u+t • v)).ker ≤ n at ht
  rw [eq] at ht
  have e := (T v - (-t⁻¹) • T u).finrank_range_add_finrank_ker
  have d := (T u).finrank_range_add_finrank_ker
  omega

theorem outside_open (L : Submodule K U) : OpenLine K {u : U | u ∉ L} := by
  intro u hu v
  have fin := Rank38.finite_hit L u (-v) hu
  apply fin.subset
  intro t ht
  change u - t • (-v) ∈ L
  rw [smul_neg,sub_neg_eq_add]
  exact not_not.mp ht

end
end Moving39
