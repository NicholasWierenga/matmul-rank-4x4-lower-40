module

public import ChartNoRow40
public import SimpleSignal40

@[expose] public section

/-! On a generic section of a full three-space without a rank-one member, the projected first conductor spans exactly the three symmetrizers. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K]


open Length39.Four.Chart Length39.Three
variable {I : Type*} [Fintype I]
variable {a : Square K I} {η f : V K} {S : Set (V K)}
variable {J : Chart K} {Q : Test K} {c : I → Kˣ}


structure Narrow (a : Square K I) (η : V K) (S : Set (V K)) : Prop where
  data : Data a η S 4
  rect : RectBound K 3 33
  full : finrank K (fullZ a η) = 4
  three : finrank K (fullMaps a η) = 3

abbrev ops (a : Square K I) (η : V K) := (fullMaps a η).subtype

def NoLine (a : Square K I) (η : V K) := ∀ F : fullMaps a η, F ≠ 0 → 2 ≤ finrank K F.val.range

namespace Narrow
variable (A : Narrow a η S)
include A

theorem physical : Physical (ops a η) :=
  ⟨A.three,(fullMaps a η).subtype_injective,full_evaluation A.data.win.prep A.full⟩

theorem covers [CharZero K] [IsAlgClosed K] [Uncountable K] : Covers (ops a η) := by
  intro b bn
  by_contra! bad
  exact A.physical.no_common A.data A.rect
    (by rintro _ ⟨x,rfl⟩;exact x.property) bn bad

theorem attainment [CharZero K] [IsAlgClosed K] [Uncountable K] (nl : NoLine a η)
    (C : Set K) (fin : C.Finite) :
    ∃ f ∈ S, FreeOver C f ∧ Typical (ops a η) f ∧
      ∃ c J Q, Ready (a.rescale c) η J Q f ∧
      Signal (symmSpace (pull (ops a η) J.vecMulLinear)) (pencil (a.rescale c) η J) ∧
      Covers (ops a η) := by
  obtain ⟨U,op,ne,peak⟩ := peak_live (ops a η)
  obtain ⟨f,⟨hf,hu⟩,fr⟩ := free_open _ ((finite_coefficients (ops a η)).union fin)
    _ (A.data.win.line.inter op) (meet_open _ _ A.data.win.line op A.data.win.live ne)
  have left : FreeOver (coefficients (ops a η)) f := by
    intro w
    obtain ⟨δ,hδ,v⟩ := fr w
    exact ⟨δ,fun _ h => hδ _ (Or.inl h),v⟩
  have right : FreeOver C f := by
    intro w
    obtain ⟨δ,hδ,v⟩ := fr w
    exact ⟨δ,fun _ h => hδ _ (Or.inr h),v⟩
  have gen : Typical (ops a η) f := ⟨left,peak _ hu⟩
  obtain ⟨fn,c,J,Q,_,rd,_⟩ := A.data.win.center f hf
  exact ⟨f,hf,right,gen,c,J,Q,rd,specialize fn rd A.data.size A.rect (A.data.win.dim _ hf)
    (by rintro _ ⟨x,rfl⟩;exact x.property) A.physical gen nl,A.covers⟩

end Narrow

end
end Length39.Four.Relations
