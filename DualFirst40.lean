module

public import ExtraClass40
public import DualLarge40

@[expose] public section

/-! The full dual kernel is at most fifteen-dimensional as soon as
there are at most four projected first-conductor words. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}

theorem small_dual [Infinite K] (rect : RectBound K 3 33) (rd : Ready a η J R f)
    (hr : Fintype.card I = 39) (small : finrank K (D3 a η J) ≤ 4) :
    finrank K (dualTest a η).ker ≤ 15 := by
  let L := (dualTest a η).ker
  let Q := DualGrowth.block a η J
  let M := M3 a η J
  let D := conductor Q M
  have sub : L ≤ Q := DualGrowth.ker_sub rd.core.hη
  have cost : 3 * finrank K Q ≤ 30 + finrank K (D3 a η J) + finrank K D :=
    DualGrowth.growth rd hr
  have le : D ≤ Q := conductor_le_of_one_mem _ _ rd.core.h1
  have lt : D < Q := lt_of_le_of_ne le (by
    intro e
    exact DualGrowth.not_invariant rd hr ((mul_le_iff_le_conductor _ _ _).mpr e.ge))
  have strict := Submodule.finrank_lt_finrank_of_lt lt
  have low := Submodule.finrank_mono sub
  change finrank K L ≤ 15
  by_contra! hi
  have eq : L = Q := Submodule.eq_of_le_of_finrank_le sub (by omega)
  have silent : L ≤ quiet a η := by
    intro y hy
    apply quiet_iff.mpr
    intro u
    have h := DFunLike.congr_fun (LinearMap.mem_ker.mp hy) u
    apply rowLinearEquiv.injective
    rw [map_zero]
    exact h
  have inc : conductor L M ≤ conductor L (Rank344.M a η) := by
    have t : conductor L M ≤ conductor Q (Rank344.M a η) :=
      DualGrowth.commuting rd.core.hη
    rwa [← eq] at t
  have left : 14 ≤ finrank K (conductor L M) := by rw [eq]; exact (by omega : 14 ≤ finrank K D)
  exact sixteen rect (DualGrowth.preparation rd) hr
    (show B0 a η ≤ L by rw [eq];exact DualGrowth.block_base rd) silent (by omega)
    (left.trans (Submodule.finrank_mono inc))

theorem no_simple [IsAlgClosed K] (rect : RectBound K 3 33) (rd : Ready a η J R f)
    (hr : Fintype.card I = 39) (small : finrank K (D3 a η J) ≤ 4)
    (h : coordinateHyperplane η) (hn : h ≠ 0)
    (φ : Dual K (planeValues a η)) (pn : φ ≠ 0)
    (z : fullZ a η) (eq : fullTable a η z = onlyRow a η h φ) : False := by
  let A : Decomposable a η :=
    ⟨DualGrowth.preparation rd,hr,rd.av,small_dual rect rd hr small,h,hn,φ,pn,z,eq⟩
  exact A.exchange.impossible

end
end Length39.Three
#print axioms Length39.Three.no_simple
