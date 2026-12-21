module

public import SixRowRead40
public import PairSharp40

@[expose] public section

/-! Evaluation on two independent blocked vectors uses exactly
seven dimensions. The zero labels therefore give actual readings. -/

namespace Length39.SixRow
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f r s v : V K}

open High39.Tests Length39.Projected Length39.Joint
variable {x y : V K}

abbrev pairAt (r x y : V K) := (readAt r x).prod (readAt r y)

theorem pair_bound (rn : r ≠ 0) (hx : response a η r x = 0) (hy : response a η r y = 0) :
    finrank K ((combined a η).map (pairAt r x y)) ≤ 2 := by
  let L := Submodule.span K {r}
  have sub : (combined a η).map (pairAt r x y) ≤ L.prod L := by
    rintro _ ⟨F,hF,rfl⟩
    obtain ⟨_,⟨R,rfl⟩,_,⟨s,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hF
    rw [map_add]
    change (R (normalizedRead a η r x) + (s ⬝ᵥ x) • r,
      R (normalizedRead a η r y) + (s ⬝ᵥ y) • r) ∈ L.prod L
    rw [show normalizedRead a η r x = 0 from Subtype.ext hx,
      show normalizedRead a η r y = 0 from Subtype.ext hy,map_zero,zero_add,zero_add]
    exact ⟨Submodule.mem_span_singleton.mpr ⟨_,rfl⟩,Submodule.mem_span_singleton.mpr ⟨_,rfl⟩⟩
  exact (Submodule.finrank_mono sub).trans ((square_cap L).trans
    (by unfold L;rw [finrank_span_singleton rn]))

theorem pair_cost (a : Square K I) (η r : V K)
    (xn : x ≠ 0) (out : y ∉ Submodule.span K {x}) :
    8 ≤ finrank K ((dualTest a η).range.map (pairAt r x y)) +
      finrank K (a.toCoefficients.supportedTests (ZeroSet a η r)) := by
  apply Four.pair_tested _ xn out
  intro i
  rw [← atom a η r x i,← atom a η r y i]
  exact ⟨_,⟨Pi.single i 1,rfl⟩,rfl⟩

theorem force [Infinite K] (A : Data a η S 6) (full : finrank K (fullZ a η) = 6)
    (hi : finrank K (planeValues a η) = 4) (low : finrank K (dualTest a η).range ≤ 25)
    (hr : r ∈ lowRows a η) :
    1 ≤ finrank K (a.toCoefficients.supportedTests (ZeroSet a η r)) ∧
      ∀ i, words a η r i = 0 → Reads a η i := by
  let _ : AddCommGroup (Double K) := LinearMap.addCommGroup
  obtain ⟨x,hx,y,hy,xn,out⟩ := Four.two_members _ hr.2
  have sub : combined a η ≤ (dualTest a η).range := combined_sub A.win.prep.hη
  have small := one_test a _ (seven A full hr)
  have lo := pair_bound hr.1 (LinearMap.mem_ker.mp hx) (LinearMap.mem_ker.mp hy)
  have b := pair_cost a η r xn out
  have high : 7 ≤ finrank K ((dualTest a η).range.map (pairAt r x y)) := by omega
  obtain ⟨eq,_,_,cut⟩ := Four.sharp (K:=K) (X:=Double K) (Y:=Pair K)
    (pairAt r x y) sub 20 7 (twenty A full hi).ge low lo high rfl
  have yes : 7 + 1 ≤ 7 + finrank K (a.toCoefficients.supportedTests (ZeroSet a η r)) :=
    b.trans (Nat.add_le_add_right eq.le _)
  refine ⟨Nat.le_of_add_le_add_left yes,?_⟩
  intro i zi
  apply read A full hi
  apply cut
  refine ⟨⟨_,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
  change (readAt r x (dualTest a η (Pi.single i 1)),readAt r y (dualTest a η (Pi.single i 1))) = 0
  rw [atom,atom,zi,zero_smul,zero_smul]
  rfl


end
end Length39.SixRow

#print axioms Length39.SixRow.force
