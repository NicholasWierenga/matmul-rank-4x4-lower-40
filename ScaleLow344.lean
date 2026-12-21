module

public import RankAlt344

@[expose] public section

/-! Only two dimension triples remain at a generic direction. -/
namespace Rect33.Low
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

theorem window_cases [IsAlgClosed K] (a : Rect K I) (hr : Fintype.card I = 32)
    (hn : a.toCoefficients.NonzeroTerms)
    (p : MvPolynomial (Fin 4) K) (pn : p ≠ 0) :
    ∃ y, MvPolynomial.eval y p ≠ 0 ∧ ∃ c, Window (a.rescale c) y ∧
    combinedGeneric (a.rescale c) y ∧
    ((finrank K (Z (a.rescale c) y) = 4 ∧ finrank K (D (a.rescale c) y) = 4 ∧
      finrank K (E (a.rescale c) y) = 6) ∨
    (finrank K (Z (a.rescale c) y) = 6 ∧ finrank K (D (a.rescale c) y) = 2 ∧
      finrank K (E (a.rescale c) y) = 4)) := by
  obtain ⟨g,hg,openG⟩ := combined_open a
  obtain ⟨y,h,c,w⟩ := regular_window a hr hn (p*g) (mul_ne_zero pn hg)
  rw [map_mul,mul_ne_zero_iff] at h
  have s : combinedGeneric (a.rescale c) y := openG y h.2
  exact ⟨y,h.1,c,w,s,only_four_or_six hr w s⟩
end
end Rect33.Low
#print axioms Rect33.Low.window_cases
