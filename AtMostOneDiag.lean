module

public import ConstantSeven

@[expose] public section

/-! Two independent diagonals would fill the six-space with
two copies of the parameter space. Every response would then
have rank at most two. -/
namespace Length39.Projected
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39 High39.Tests
noncomputable section
variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable (D : Submodule K (X →ₗ[K] V K)) (J : X →ₗ[K] V K)


theorem dual_dim : finrank K (Dual K D) = finrank K D := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=X →ₗ[K] V K) _
  unfold Dual
  rw [Module.finrank_linearMap,finrank_self,mul_one]

theorem at_most_one (small : finrank K D ≤ 6) (dx : finrank K X = 3)
    (rank : ∀ u, u ≠ 0 → finrank K (Q D u).ker ≤ 1)
    (inj : Function.Injective J)
    (s : V K) (sn : s ≠ 0) (hs : diag J s ∈ (pack D).range)
    (t : V K) (ht : diag J t ∈ (pack D).range) : t ∈ Submodule.span K {s} := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=X →ₗ[K] V K) _
  by_contra out
  obtain ⟨x,xs,xt⟩ := unit_separate s t
    (by
      intro mem
      have tn : t ≠ 0 := fun e => out (by rw [e];exact Submodule.zero_mem _)
      have he := Submodule.eq_of_le_of_finrank_le
        ((Submodule.span_singleton_le_iff_mem _ _).mpr mem)
        (by rw [finrank_span_singleton sn,finrank_span_singleton tn])
      exact out (he.ge (Submodule.subset_span (Set.mem_singleton _))))
  obtain ⟨y,yt,ys⟩ := unit_separate t s out
  obtain ⟨g,hg⟩ := hs
  obtain ⟨k,hk⟩ := ht
  let T := (unpack D g).prod (unpack D k)
  have le : (J.prodMap J).range ≤ T.range := by
    rintro _ ⟨⟨u,w⟩,rfl⟩
    refine ⟨Q D u x + Q D w y,?_⟩
    apply Prod.ext
    · change unpack D g (_ + _) = J u
      rw [map_add,pair_value D J hg,pair_value D J hg,xs,ys,one_smul,zero_smul,add_zero]
    change unpack D k (_ + _) = J w
    rw [map_add,pair_value D J hk,pair_value D J hk,xt,yt,one_smul,zero_smul,zero_add]
  have jinj : Function.Injective (J.prodMap J) :=
    fun _ _ e => Prod.ext (inj (congrArg Prod.fst e)) (inj (congrArg Prod.snd e))
  have hi := Submodule.finrank_mono le
  rw [LinearMap.finrank_range_of_inj jinj,Module.finrank_prod,dx] at hi
  have ti : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    have d := T.finrank_range_add_finrank_ker
    rw [dual_dim D] at d
    exact Submodule.finrank_eq_zero.mp (by omega)
  let P := (dotProductBilin K K s).prod (dotProductBilin K K t)
  let _ : Nontrivial X := Module.nontrivial_of_finrank_pos (show 0 < finrank K X by omega)
  obtain ⟨u,un⟩ := exists_ne (0 : X)
  have sub : P.ker ≤ (Q D u).ker := by
    intro b hb
    apply LinearMap.mem_ker.mpr
    apply ti
    rw [map_zero]
    have bs : b ⬝ᵥ s = 0 := (dotProduct_comm b s).trans (congrArg Prod.fst (LinearMap.mem_ker.mp hb))
    have bt : b ⬝ᵥ t = 0 := (dotProduct_comm b t).trans (congrArg Prod.snd (LinearMap.mem_ker.mp hb))
    exact Prod.ext ((pair_value D J hg u b).trans (by rw [bs,zero_smul];rfl))
      ((pair_value D J hk u b).trans (by rw [bt,zero_smul];rfl))
  have lim := (Submodule.finrank_mono sub).trans (rank u un)
  have d := P.finrank_range_add_finrank_ker
  have max := P.range.finrank_le
  rw [Module.finrank_prod,finrank_self] at max
  rw [show finrank K (V K) = 4 by simp [V]] at d
  omega

end
end Length39.Projected
