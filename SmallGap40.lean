module

public import CodeBudget40
public import CodeSupport40
public import ExcludeZero40

@[expose] public section

/-! At most twenty product dimensions force a strict gap. The proof
uses a constant evaluation rank argument and the shortened conic bound. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [CharZero K] [IsAlgClosed K]
variable {a : Square K I} {η : V K} {J : Chart K} {R : Test K} {f : V K}
variable {n : ℕ}

namespace Selected
variable (G : Selected a η J R f n)
include G

theorem strict_gap (rect : RectBound K 3 33) (hn : n ≤ 2)
    (low : finrank K (M3 a η J * B0 a η) ≤ 20) :
    finrank K (D3 a η J) < finrank K (projected a η J) := by
  by_contra! small
  obtain ⟨dz,_,db,_⟩ := G.toGood.first_range rect hn
  have dmax := G.toGood.at_most_five rect G.mx G.thin G.fn G.loss
  obtain ⟨S,ds,rows⟩ := G.toGood.fixed_row_space rect G.loss hn low small dmax
  have growth := fixed_growth rect G.rd G.size G.safe S (by omega) (by omega)
  have cap := product_space a η J R G.rd.core S rows
  omega

theorem five_profile (rect : RectBound K 3 33) (hn : n ≤ 2)
    (hd : 5 ≤ finrank K (D3 a η J)) :
    finrank K (D3 a η J) = 5 ∧
      ((finrank K (M3 a η J * B0 a η) = 20 ∧ finrank K (projected a η J) = 6 ∧
        finrank K (Rank344.D a η) = 2 ∧ finrank K (Rank344.E a η) = 5) ∨
       (finrank K (M3 a η J * B0 a η) = 21 ∧ finrank K (projected a η J) ≤ 6 ∧
        finrank K (Rank344.D a η) = 3 ∧ finrank K (Rank344.E a η) = 6)) := by
  have cost := G.toGood.five_cost G.loss hd
  obtain ⟨cap,d,e,b⟩ := G.toGood.at_five rect hd
  have step := G.toGood.at_most_five rect G.mx G.thin G.fn G.loss
  have extra := extra_product G.rd.core G.size
  obtain ⟨_,_,three,two⟩ := first_cap rect G.rd G.size
  have gap := G.strict_gap rect hn
  have big := G.toGood.full_six G.mx G.thin G.fn
  omega

theorem four_profile (rect : RectBound K 3 33) (hn : n ≤ 2)
    (hd : finrank K (D3 a η J) = 4) :
    n = 2 ∧
    (finrank K (M3 a η J * B0 a η) ≤ 20 →
      5 ≤ finrank K (projected a η J) ∧ finrank K (projected a η J) ≤ 6 ∧
      finrank K (Rank344.D a η) ≤ 2 ∧ finrank K (Rank344.E a η) ≤ 5) := by
  have step := G.toGood.first_range rect hn
  obtain ⟨d,_,three,_⟩ := first_cap rect G.rd G.size
  obtain ⟨_,four,_⟩ := first_cap rect G.rd G.size
  have big := G.toGood.full_six G.mx G.thin G.fn
  have rows := G.toGood.row_bound
  have gap := G.strict_gap rect hn
  omega

end Selected
end
end Length39.Small

#print axioms Length39.Small.Selected.five_profile
#print axioms Length39.Small.Selected.four_profile
