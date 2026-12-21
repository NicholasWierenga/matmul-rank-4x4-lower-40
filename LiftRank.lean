module

public import GrowthFour

@[expose] public section

/-! Lifts of all pure tensors give the full linear map space
with values in the target subspace. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K X Y : Type*} [Field K]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
variable (Q : X →ₗ[K] V K →ₗ[K] Y) (W : Submodule K Y)

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
theorem lift_all (lifts : ∀ v : V K, ∀ y ∈ W, tensor v y ∈ Q.range)
    (T : V K →ₗ[K] W) : W.subtype.comp T ∈ Q.range := by
  let e : Fin 4 → V K := fun j => Pi.single j 1
  have split (x : V K) : ∑ i, x i • e i = x := by
    funext j
    simp [e,Pi.single_apply,Finset.sum_apply]
  have eq : ∑ i, tensor (e i) (T (e i)).val = W.subtype.comp T := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    change ∑ i, (e i ⬝ᵥ x) • (T (e i)).val = _
    have h := congrArg (W.subtype.comp T) (split x)
    simp only [map_sum,map_smul,LinearMap.comp_apply,Submodule.subtype_apply] at h
    simp only [e,single_dotProduct,one_mul]
    exact h
  rw [← eq]
  exact Submodule.sum_mem _ (fun j _ => lifts (e j) _ (T (e j)).property)

omit [FiniteDimensional K Y] in
theorem lifted_rank (lifts : ∀ v : V K, ∀ y ∈ W, tensor v y ∈ Q.range)
    (D : Submodule K X) (hd : ∀ x, x ∈ D ↔ ∀ v, Q x v ∈ W) :
    finrank K Q.ker + 4 * finrank K W ≤ finrank K D := by
  let E : (V K →ₗ[K] W) →ₗ[K] V K →ₗ[K] Y := W.subtype.compRight K
  have inj : Function.Injective E := fun T S h =>
    LinearMap.ext (fun x => Subtype.ext (DFunLike.congr_fun h x))
  have le : E.range ≤ D.map Q := by
    rintro _ ⟨T,rfl⟩
    obtain ⟨x,hx⟩ := lift_all Q W lifts T
    exact ⟨x,(hd x).mpr (fun v => by rw [hx];exact (T v).property),hx⟩
  have hi := Submodule.finrank_mono le
  rw [LinearMap.finrank_range_of_inj inj,Module.finrank_linearMap,
    show finrank K (V K) = 4 by simp [V]] at hi
  have sub : Q.ker ≤ D := fun x hx => (hd x).mpr (fun v => by
    rw [LinearMap.mem_ker.mp hx,LinearMap.zero_apply];exact W.zero_mem)
  have d := count_kernel Q D
  rw [inf_eq_right.mpr sub] at d
  omega

end
end High39
