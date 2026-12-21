module

public import MatrixTests

@[expose] public section

/-! At a blocked pair, the combined readings account for at
most one dimension of evaluation. -/
namespace High39.Tests
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable (D : Submodule K (X →ₗ[K] V K)) (J : X →ₗ[K] V K)

omit [FiniteDimensional K X] in
theorem blocked {u : X} {b : V K} (np : J u ≠ 0) (zero : Q D u b = 0) :
    finrank K ((both D J).map (atPair u b)) ≤ 1 := by
  have sub : (both D J).map (atPair u b) ≤ Submodule.span K {J u} := by
    rintro _ ⟨F,hF,rfl⟩
    obtain ⟨_,⟨g,rfl⟩,_,⟨s,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hF
    rw [map_add]
    change unpack D g (Q D u b) + (s ⬝ᵥ b) • J u ∈ _
    rw [zero,map_zero,zero_add]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  exact (Submodule.finrank_mono sub).trans_eq (finrank_span_singleton np)

theorem blocked_bound (W : Submodule K (Space K X)) (sub : both D J ≤ W)
    (cap : finrank K W ≤ 25) {u : X} {b : V K} (np : J u ≠ 0) (zero : Q D u b = 0) :
    finrank K (both D J) + finrank K (W.map (atPair u b)) ≤ 26 := by
  let _ : AddCommGroup (Space K X) := LinearMap.addCommGroup
  let L := atPair u b
  have small := blocked D J np zero
  have le := Submodule.finrank_mono (inf_le_inf_right L.ker sub)
  have t := count_kernel (K:=K) (X:=Space K X) (Z:=V K) L (both D J)
  have h := count_kernel (K:=K) (X:=Space K X) (Z:=V K) L W
  change finrank K ((both D J).map L) ≤ 1 at small
  change finrank K (both D J) + finrank K (W.map L) ≤ 26
  omega

end
end High39.Tests
