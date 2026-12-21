module

public import MatrixTests

@[expose] public section

/-! Five independent column maps allow at most one independent
diagonal among their coordinate readings. -/
namespace High39.Tests
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable (D : Submodule K (X →ₗ[K] V K)) (J : X →ₗ[K] V K)

theorem dual_size (five : finrank K D = 5) : finrank K (Dual K D) = 5 := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=X →ₗ[K] V K) _
  unfold Dual
  rw [Module.finrank_linearMap,finrank_self,mul_one,five]

omit [FiniteDimensional K X] in
theorem pair_value {s : V K} {g : Fin 4 → D} (h : pack D g = diag J s) (u : X) (x : V K) :
    unpack D g (Q D u x) = (x ⬝ᵥ s) • J u := by
  rw [dotProduct_comm]
  exact DFunLike.congr_fun (DFunLike.congr_fun h u) x

theorem overlap (five : finrank K D = 5) (large : 3 ≤ finrank K X)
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
  have cap := (Submodule.finrank_mono le).trans T.finrank_range_le
  rw [LinearMap.finrank_range_of_inj jinj,Module.finrank_prod,dual_size D five] at cap
  omega

theorem mixed_size (five : finrank K D = 5) (large : 3 ≤ finrank K X)
    (inj : Function.Injective J) (p : X) (np : J p ≠ 0) :
    23 ≤ finrank K (both D J) := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=X →ₗ[K] V K) _
  let _ : AddCommGroup (Space K X) := LinearMap.addCommGroup
  let C := (pack D).range
  let L := (diag J).range
  have cap : finrank K ↥(C ⊓ L : Submodule K (Space K X)) ≤ 1 := by
    by_cases bot : C ⊓ L = ⊥
    · rw [bot,finrank_bot];decide
    obtain ⟨_,⟨hs,⟨s,rfl⟩⟩,hn⟩ := (Submodule.ne_bot_iff _).mp bot
    have sn : s ≠ 0 := fun e => hn (by rw [e,map_zero])
    have sub : C ⊓ L ≤ Submodule.span K {diag J s} := by
      rintro _ ⟨ht,⟨t,rfl⟩⟩
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (overlap D J five large inj s sn hs t ht)
      exact Submodule.mem_span_singleton.mpr ⟨c,by rw [← map_smul,hc]⟩
    exact (Submodule.finrank_mono sub).trans_eq (finrank_span_singleton (show diag J s ≠ 0 from hn))
  have dl : finrank K L = 4 := by
    unfold L
    rw [LinearMap.finrank_range_of_inj (diag_inj J p np)]
    simp [V]
  have dc : finrank K C = 20 := by
    unfold C
    rw [LinearMap.finrank_range_of_inj (pack_inj D)]
    simp [five,Module.finrank_pi_fintype]
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (K:=K) (V:=Space K X) C L
  change 23 ≤ finrank K ↥(C ⊔ L : Submodule K (Space K X))
  omega

end
end High39.Tests
