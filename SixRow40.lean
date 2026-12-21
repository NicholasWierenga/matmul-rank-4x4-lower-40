module

public import SixRowClass40
public import SixRowPair40
public import ZeroClasses40

@[expose] public section

/-! No low full row when both conductors have dimension six,
the full response dimension is four, and the full dual span
has dimension at most twenty-five. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] [Infinite K]
variable {a : Square K I} {η : V K} {S : Set (V K)} {r : V K}
namespace SixRow

theorem no_support (A : Data a η S 6) (rect : RectBound K 3 33)
    (full : finrank K (fullZ a η) = 6) (hi : finrank K (planeValues a η) = 4)
    (rn : r ≠ 0) (read : ∀ i, words a η r i = 0 → Reads a η i) :
    finrank K (a.toCoefficients.supportedTests (ZeroSet a η r)) = 0 := by
  apply Four.no_support
  intro p core
  by_contra pn
  let prep := A.win.prep
  let G := ZeroSet a η r
  have big : ¬ G.ncard ≤ 3 := fun h => pn (no_three a G h p core)
  obtain ⟨i,hi'⟩ := Set.nonempty_iff_ne_empty.mpr
    (show G ≠ ∅ from fun e => big (by rw [e,Set.ncard_empty];decide))
  obtain ⟨u,hu⟩ := unit_row prep
  have expr (j : I) (hj : words a η r j = 0) :
      (u ⬝ᵥ p) • pts a η j = p := by
    have small := few prep A.size full hi rn read j hj
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (on_axis prep j hj small pn core)
    have one : u ⬝ᵥ pts a η j = 1 := (words_apply _ _ _ _).symm.trans (congrFun hu j)
    have e : u ⬝ᵥ p = c := by rw [← hc,dotProduct_smul,one,smul_eq_mul,mul_one]
    rw [e,hc]
  have un : u ⬝ᵥ p ≠ 0 := fun h => pn ((expr i hi').symm.trans (by rw [h,zero_smul]))
  apply big
  apply Four.small_class rect A i hi'
  intro j hj v
  have eq := smul_right_injective (M:=V K) un ((expr i hi').trans (expr j hj).symm)
  rw [words_apply,words_apply,eq]

end SixRow

theorem six_ranks (A : Data a η S 6) (rect : RectBound K 3 33)
    (full : finrank K (fullZ a η) = 6) (hi : finrank K (planeValues a η) = 4)
    (low : finrank K (dualTest a η).range ≤ 25)
    (r : V K) (rn : r ≠ 0) : finrank K (response a η r).ker ≤ 1 := by
  by_contra! bad
  have hr : r ∈ lowRows a η := ⟨rn,bad⟩
  obtain ⟨positive,read⟩ := SixRow.force A full hi low hr
  rw [SixRow.no_support A rect full hi rn read] at positive
  omega

end
end Length39
#print axioms Length39.six_ranks

