module

public import AtMostOneDiag
public import FiveClear

@[expose] public section

/-! Equality in the projected budget. -/
namespace Length39.Projected
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39 High39.Tests
noncomputable section
variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable (D : Submodule K (X →ₗ[K] V K)) (J : X →ₗ[K] V K)


structure Profile (W : Submodule K (Space K X)) : Prop where
  dx : finrank K X = 3
  inj : Function.Injective J
  rank : ∀ u, u ≠ 0 → finrank K (Q D u).ker ≤ 1
  sub : both D J ≤ W
  cap : finrank K W ≤ 26
  low : ∀ u, u ≠ 0 → ∀ b, b ≠ 0 → 3 ≤ finrank K (W.map (atPair u b))

namespace Profile
variable {D J} {W : Submodule K (Space K X)} (A : Profile D J W)
include A

theorem sum_eq :
    finrank K (both D J) + finrank K ↥((pack D).range ⊓ (diag J).range :
      Submodule K (Space K X)) = 4 * finrank K D + 4 := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=X →ₗ[K] V K) _
  let _ : AddCommGroup (Space K X) := LinearMap.addCommGroup
  let _ : Nontrivial X := Module.nontrivial_of_finrank_pos (by rw [A.dx];decide)
  obtain ⟨p,pn⟩ := exists_ne (0 : X)
  have jp : J p ≠ 0 := fun h => pn (A.inj (h.trans J.map_zero.symm))
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (K:=K) (V:=Space K X)
    (pack D).range (diag J).range
  rw [LinearMap.finrank_range_of_inj (pack_inj D),
    LinearMap.finrank_range_of_inj (diag_inj J p jp),
    show finrank K (Fin 4 → D) = 4 * finrank K D by simp [Module.finrank_pi_fintype],
    show finrank K (V K) = 4 by simp [V]] at eq
  exact eq

theorem five : finrank K D ≤ 5 := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=X →ₗ[K] V K) _
  let _ : AddCommGroup (Space K X) := LinearMap.addCommGroup
  let C := (pack D).range
  let L := (diag J).range
  have high := (Submodule.finrank_mono A.sub).trans A.cap
  have low := Submodule.finrank_mono (show C ≤ both D J from le_sup_left)
  have dc : finrank K C = 4 * finrank K D := by
    unfold C
    rw [LinearMap.finrank_range_of_inj (pack_inj D)]
    simp [Module.finrank_pi_fintype]
  have small : finrank K D ≤ 6 := by omega
  have cap : finrank K ↥(C ⊓ L : Submodule K (Space K X)) ≤ 1 := by
    by_cases bot : C ⊓ L = ⊥
    · rw [bot,finrank_bot];decide
    obtain ⟨_,⟨hs,⟨s,rfl⟩⟩,hn⟩ := (Submodule.ne_bot_iff _).mp bot
    have sn : s ≠ 0 := fun e => hn (by rw [e,map_zero])
    have sub : C ⊓ L ≤ Submodule.span K {diag J s} := by
      rintro _ ⟨ht,⟨t,rfl⟩⟩
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
        (at_most_one D J small A.dx A.rank A.inj s sn hs t ht)
      exact Submodule.mem_span_singleton.mpr ⟨c,by rw [← map_smul,hc]⟩
    exact (Submodule.finrank_mono sub).trans_eq (finrank_span_singleton (show diag J s ≠ 0 from hn))
  have e := A.sum_eq
  unfold C L at cap
  omega

variable [IsAlgClosed K] (d : finrank K D = 5)
include d

theorem mixed : finrank K (both D J) = 24 := by
  let _ : AddCommGroup (Space K X) := LinearMap.addCommGroup
  have e := A.sum_eq
  have zero : (pack D).range ⊓ (diag J).range = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨h,⟨s,rfl⟩⟩
    rw [clear D J d A.dx A.rank A.inj s h,map_zero]
    exact Submodule.zero_mem _
  rw [zero,finrank_bot,d] at e
  omega

theorem tight_at {u : X} (un : u ≠ 0) {b : V K} (bn : b ≠ 0)
    (z : Q D u b = 0) : finrank K (W.map (atPair u b)) = 3 ∧
      W ⊓ (atPair u b).ker ≤ both D J := by
  let _ : AddCommGroup (Space K X) := LinearMap.addCommGroup
  have jn : J u ≠ 0 := fun h => un (A.inj (h.trans J.map_zero.symm))
  exact tight (K:=K) (X:=Space K X) (Z:=V K) (atPair u b) _ _ A.sub (A.mixed d)
    A.cap (blocked D J jn z) (A.low u un b bn)

theorem some_zero : ∃ u : X, u ≠ 0 ∧ ∃ b, b ≠ 0 ∧ Q D u b = 0 := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=X →ₗ[K] V K) _
  exact bigger_drop (K:=K) (A:=X) (Y:=V K) (F:=Dual K D) A.dx (by simp [V])
    (dual_size D d).le (Q D)

theorem saturated : finrank K W = 26 := by
  let _ : AddCommGroup (Space K X) := LinearMap.addCommGroup
  obtain ⟨u,un,b,bn,z⟩ := A.some_zero d
  have jn : J u ≠ 0 := fun h => un (A.inj (h.trans J.map_zero.symm))
  have small := blocked D J jn z
  have le := Submodule.finrank_mono (inf_le_inf_right (atPair u b).ker A.sub)
  have t := count_kernel (K:=K) (X:=Space K X) (Z:=V K) (atPair u b) (both D J)
  have h := count_kernel (K:=K) (X:=Space K X) (Z:=V K) (atPair u b) W
  rw [A.mixed d] at t
  rw [(A.tight_at d un bn z).1] at h
  have hi := A.cap
  omega

end Profile
end
end Length39.Projected
