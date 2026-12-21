module

public import ProjectedReadings

@[expose] public section

/-! A rank increment of at most one forces all surviving zero
labels onto an evaluated output line. -/
namespace Length39.Projected
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last High39.Tests

namespace Drop
variable [IsAlgClosed K] {w : coordinateHyperplane f} (B : Drop a η S f w)
include B


theorem focus {G : Set I} (off : ∀ i ∈ G, words a η w.val i = 0)
    (x y : coordinateHyperplane f) (Z : Submodule K (Value a η f))
    (one : (rowQ a η f x).range ≤ Z) (two : (rowQ a η f y).range ≤ Z)
    (cost : finrank K Z ≤ finrank K (rowQ a η f x).range + 1)
    (zero : ∀ i ∈ G, words a η x.val i = 0)
    (live : ∀ i ∈ G, words a η y.val i ≠ 0) : G.ncard ≤ 3 := by
  let _ : AddCommGroup (projectedMaps a η f) := Submodule.addCommGroup (R:=K) _
  let _ : AddCommGroup (Value a η f) := LinearMap.addCommGroup
  let U := (rowQ a η f x).range
  let T := U.mkQ.comp (rowQ a η f y)
  have sub : T.range ≤ Z.map U.mkQ := by
    rintro _ ⟨b,rfl⟩
    exact ⟨_,two ⟨b,rfl⟩,rfl⟩
  have sm : finrank K T.range ≤ 1 := by
    have h := count_kernel (K:=K) (X:=Value a η f) (Z:=Value a η f ⧸ U) U.mkQ Z
    rw [Submodule.ker_mkQ,inf_eq_right.mpr one] at h
    apply (Submodule.finrank_mono sub).trans
    exact (show ∀ a b c : ℕ, a + b = c → c ≤ b + 1 → a ≤ 1 by omega) _ _ _ h cost
  let L := coordinateOrthogonal T.ker
  have low : finrank K L ≤ 1 := by
    unfold L
    rw [finrank_coordinateOrthogonal,Fintype.card_fin]
    have h := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=V K)
      (V₂:=Value a η f ⧸ U) T
    rw [show finrank K (V K) = 4 by simp [V]] at h
    exact (show ∀ k l : ℕ, k+l=4 → k ≤ 1 → 4-l ≤ 1 by omega) _ _ h sm
  apply B.support off L low
  intro i hi b hb
  obtain ⟨R,hR⟩ := B.readings i (off i hi)
  have inc : rowQ a η f y b ∈ U :=
    (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hb)
  obtain ⟨c,hc⟩ := inc
  have e := congrArg R hc
  rw [hR,hR,zero i hi,zero_mul] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (live i hi)

end Drop
end
end Length39.Projected
