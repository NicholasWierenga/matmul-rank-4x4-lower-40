module

public import DenseLow40

@[expose] public section

/-! Evaluation of the five-dimensional chart has rank at least three
at each nonzero row, and is surjective at some row. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Three SixLimit
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [CharZero K] [IsAlgClosed K]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {c : I → Kˣ} {S : Set (V K)}

namespace Low

omit [CharZero K] [IsAlgClosed K] in
theorem eval_three (G : Low a η J R f) (u : P3 K) (un : u ≠ 0) :
    3 ≤ finrank K (evalH a η J u).range := by
  have upper := chart_upper a η J G.rd.core.hη
  have bound := Rank38.row_cap a η J R G.rd.core u un
  have h := (evalH a η J u).finrank_range_add_finrank_ker
  rw [G.five] at h
  have cap := G.small
  omega

theorem onto (G : Low a η J R f) (rect : RectBound K 3 33) :
    ∃ u : P3 K, Function.Surjective (evalH a η J u) := by
  by_contra! no
  have dim (u : P3 K) (un : u ≠ 0) : finrank K (chartEval a η J u).range = 3 := by
    have hi := Submodule.finrank_lt_finrank_of_lt
      (lt_top_iff_ne_top.mpr (mt LinearMap.range_eq_top.mp (no u)))
    rw [finrank_top,show finrank K (V K) = 4 by simp [V]] at hi
    exact le_antisymm (Nat.le_of_lt_succ hi) (G.eval_three _ un)
  have symm (d : D3 a η J) (u v : P3 K) : pencil a η J d u v = pencil a η J d v u :=
    pencil_sym a η J G.rd.core.hη _ ⟨d,rfl⟩ u v
  have inj := pencil_faithful rect G.rd G.size (G.dim.le.trans (by decide))
  have free (d : D3 a η J) (kill : ∀ u v, pencil a η J d u v = 0) : d = 0 := by
    apply inj
    rw [map_zero]
    exact LinearMap.ext fun u => LinearMap.ext (kill u)
  obtain ⟨L,dl,le⟩ := fixed_rows (chartEval a η J) (pencil a η J) (Y a η J) symm
    (fun d u v => by
      change v ᵥ* (J * first a η J d u) = rowLinearEquiv (J * first a η J d u) v
      rw [rowLinearEquiv_apply,Matrix.vecMulLinear_apply]) 3 le_rfl dim G.four.ge free
        (pencil_spans a η J) (by decide)
  obtain ⟨u,un⟩ := exists_ne (0 : P3 K)
  have size := (dim u un).ge.trans (Submodule.finrank_mono (le u))
  have growth := fixed_growth rect G.rd G.size G.safe L (by omega) dl
  have cap := product_space a η J R G.rd.core L (fun C hc v => le v ⟨⟨C,hc⟩,rfl⟩)
  have low := G.small
  rw [G.five] at cap
  omega

end Low
end
end Length39.Small
#print axioms Length39.Small.Low.onto
