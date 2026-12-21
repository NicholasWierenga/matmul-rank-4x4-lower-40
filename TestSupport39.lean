module

public import ChartPlanes39

@[expose] public section

/-! At dual dimension 26 there can be only one independent
kernel word supported on the zero set of a multiplier. -/
namespace Length39.Projected
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last High39.Tests


variable {G : Set I}
open scoped Classical

theorem support_bound (prep : Prepared a η) (hr : Fintype.card I = 39)
    (big : finrank K (chartSpan a η f) = 26)
    (rn : r ≠ 0) (off : ∀ i ∈ G, words a η r i = 0)
    (L : Submodule K (Space K (coordinateHyperplane f))) (small : finrank K L ≤ 2)
    (all : ∀ i ∈ G, chartTest a η f (Pi.single i 1) ∈ L) : G.ncard ≤ 3 := by
  let _ : AddCommGroup (Space K (coordinateHyperplane f)) := LinearMap.addCommGroup
  let T := chartTest a η f
  let R : (I → K) →ₗ[K] (↥Gᶜ → K) := LinearMap.pi fun j => LinearMap.proj j.val
  let H := R.ker
  have missing (z : I → K) (hz : z ∈ H) (i : I) (hi : i ∉ G) : z i = 0 :=
    congrFun (LinearMap.mem_ker.mp hz) ⟨i,hi⟩
  have low : G.ncard ≤ finrank K H := by
    have e := R.finrank_range_add_finrank_ker
    have h := R.range.finrank_le
    rw [Module.finrank_fintype_fun_eq_card,hr] at e
    rw [Module.finrank_fintype_fun_eq_card,Set.fintypeCard_eq_ncard] at h
    have sz := G.ncard_add_ncard_compl
    rw [Nat.card_eq_fintype_card,hr] at sz
    unfold H
    omega
  have image : H.map T ≤ L := by
    rintro _ ⟨z,hz,rfl⟩
    have e : ∑ i, z i • (Pi.single i 1 : I → K) = z := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    rw [← e,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    by_cases hi : i ∈ G
    · exact L.smul_mem _ (all _ hi)
    rw [missing z hz i hi,zero_smul]
    exact L.zero_mem
  let D := H ⊓ T.ker
  have eq : (D ⊓ B0 a η : Submodule K (I → K)) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have zero : words a η r * x = 0 := by
      funext i
      rw [Pi.mul_apply,Pi.zero_apply]
      by_cases hi : i ∈ G
      · rw [off i hi,zero_mul]
      rw [missing x hx.1.1 i hi,mul_zero]
    exact (prep.hnz _ (words_mem _ _ r) _ hx.2 zero).resolve_left
      (fun e => rn (words_injective _ _ prep.hη (e.trans (map_zero _).symm)))
  have sub : D ⊔ B0 a η ≤ T.ker := sup_le inf_le_right
    (fun x hx => killed (fun u _ => quiet_iff.mp (base_quiet prep hx) u))
  have cost := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=I → K)
    (V₂:=Space K (coordinateHyperplane f)) T
  rw [chart_eq] at big
  rw [Module.finrank_fintype_fun_eq_card,hr,show finrank K T.range = 26 from big] at cost
  have hi := Submodule.finrank_mono sub
  have both := Submodule.finrank_sup_add_finrank_inf_eq D (B0 a η)
  rw [eq,finrank_bot,b_dim _ _ prep.hη] at both
  have top := (Submodule.finrank_mono image).trans small
  have dim := count_kernel (K:=K) (X:=I → K) (Z:=Space K (coordinateHyperplane f)) T H
  change finrank K (H.map T) + finrank K D = finrank K H at dim
  omega

end
end Length39.Projected
