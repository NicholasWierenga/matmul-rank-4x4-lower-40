module

public import AxisCases40
public import DiagonalEnd40

@[expose] public section

/-! The generic three-space case supplies a pole. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K]

open Length39.Four.Chart Length39.Three

variable {I : Type*} [Fintype I] {a : Square K I} {η : V K} {S : Set (V K)}

theorem Narrow.axes [CharZero K] [Uncountable K] [IsAlgClosed K]
    (A : Narrow a η S) (nl : NoLine a η) (C : Set K) (fin : C.Finite) :
    ∃ f, FreeOver C f ∧ Typical (ops a η) f ∧
      ∃ y b : V K, ∃ α : Dual K (fullMaps a η), ∃ l : V K, ∃ i : fullMaps a η,
        Pole (ops a η) f y b l α i := by
  apply A.axes_of_no_diagonal nl C fin
  rintro f gen fn ⟨v,h,b,α,l,fv,lv,ah,eq⟩
  exact A.physical.no_diagonal gen fn nl v h b α l fv lv ah eq

end
end Length39.Four.Relations

#print axioms Length39.Four.Relations.Narrow.axes
