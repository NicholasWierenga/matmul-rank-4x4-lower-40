module

public import NoBlock344

@[expose] public section

/-! The normalized window can be chosen with nonvanishing first
conductor products and second conductor dimension four, five or six. -/
namespace Rect33.Low
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable [IsAlgClosed K]
variable {a : Rect K I} {η : V K}

theorem first_nz (hr : Fintype.card I = 32) (n : Normal a η) (dir : MatrixDirectionGeneric a.U η) :
    ∀ m ∈ M a η, ∀ y ∈ D a η, m*y = 0 → m = 0 ∨ y = 0 := by
  intro m hm y hy e
  by_cases mn : m = 0
  · exact Or.inl mn
  exact Or.inr (by_contra fun yn =>
    no_block hr (block_of_zero hr n dir y hy yn m hm mn e) n)

structure Window (a : Rect K I) (η : V K) : Prop where
  n : Normal a η
  dir : MatrixDirectionGeneric a.U η
  safe : GenericDeletion a η
  nz : ∀ m ∈ M a η, ∀ y ∈ D a η, m*y = 0 → m = 0 ∨ y = 0
  low : 4 ≤ finrank K (Z a η)
  high : finrank K (Z a η) ≤ 6
  sum : 8 ≤ finrank K (D a η) + finrank K (Z a η)
  growth : finrank K (D a η) + 2 ≤ finrank K (E a η)
  cap : finrank K (E a η) ≤ 6

theorem regular_window (a : Rect K I) (hr : Fintype.card I = 32)
    (hn : a.toCoefficients.NonzeroTerms)
    (p : MvPolynomial (Fin 4) K) (pn : p ≠ 0) :
    ∃ y, MvPolynomial.eval y p ≠ 0 ∧ ∃ c, Window (a.rescale c) y := by
  obtain ⟨q,hq,good⟩ := RectDirection.direction_open a.U
  obtain ⟨y,h,c,n,safe,lo,hi⟩ := Two.low_window a hr hn (p*q) (mul_ne_zero pn hq)
  rw [map_mul,mul_ne_zero_iff] at h
  let scale := fun i => ((c i)⁻¹ : Kˣ).val
  have non : ∀ i, scale i ≠ 0 := fun _ => Units.ne_zero _
  have dir := RectDirection.direction_scale a.U y (good y h.2) scale non
  have b := bounds _ _ hr n
  have sum := b.sum
  have growth := b.growth (by omega)
  exact ⟨y,h.1,c,n,dir,safe,first_nz hr n dir,lo,hi,sum,growth,b.ehigh⟩

end
end Rect33.Low

#print axioms Rect33.Low.first_nz
#print axioms Rect33.Low.regular_window

