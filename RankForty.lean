module

public import ReductionForty
public import OneGlobal40
public import AxisPlane40
public import Stationary40
public import Steep40
public import PoleFlat40

@[expose] public section

/-! The exact rank of four-by-four complex matrix multiplication is at least 40. -/

namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
variable {K I : Type*} [Field K] [Fintype I] [CharZero K] [IsAlgClosed K] [Uncountable K]
variable {a : Square K I} {η : V K} {S : Set (V K)}

theorem Narrow.absurd (A : Narrow a η S) (nl : NoLine a η) : False := by
  obtain ⟨f,_,gen,y,b,α,l,i,Z⟩ := A.axes nl ∅ Set.finite_empty
  obtain ⟨p,eq,pe,ag,pg⟩ := A.stationary nl Z gen
  by_cases rank : 3 ≤ finrank K (ops a η i).range
  · exact Z.steep_absurd A.physical gen rank p eq pe ag pg
  have flat : finrank K (ops a η i).range = 2 :=
    le_antisymm (Nat.le_of_not_gt rank) (nl i Z.inn)
  exact Z.flat_absurd A.physical gen A.covers flat p ag pe pg

end Length39.Four.Relations

namespace MatrixRankCertificate

theorem lower40 : Claim 4 4 4 40 := by
  apply by_extension
  intro K _ _ _ _ a hn
  apply Length39.reduce_to_three_maps a hn (Fintype.card_fin 39)
  intro b η S A gen
  exact A.absurd (Length39.Four.Relations.no_rank_one A gen)

end MatrixRankCertificate

#print axioms Length39.Four.Relations.Narrow.absurd
#print axioms MatrixRankCertificate.lower40
