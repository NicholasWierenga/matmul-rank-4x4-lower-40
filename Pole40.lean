module

public import SimpleAxis40

@[expose] public section

/-! A rank-two evaluation with its associated plane and common row. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K]

open Length39.Four.Chart Length39.Three
variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]

structure Pole (T : H →ₗ[K] End K (V K)) (f y b l : V K) (α : Dual K H) (i : H) : Prop where
  fn : f ≠ 0
  yn : y ≠ 0
  fy : f ⬝ᵥ y = 0
  bn : b ≠ 0
  ly : l ⬝ᵥ y = 0
  an : α ≠ 0
  live : ∃ v, f ⬝ᵥ v = 0 ∧ l ⬝ᵥ v ≠ 0
  eq : ∀ h v, f ⬝ᵥ v = 0 → b ⬝ᵥ T h v = α h * (l ⬝ᵥ v)
  inn : i ≠ 0
  size : finrank K (T.flip y).range = 2
  plane : ∀ v, f ⬝ᵥ v = 0 → T i v ∈ (T.flip y).range
  read : ∃ c : V K, ∀ h, c ⬝ᵥ T h y = α h
  van : ∀ v, f ⬝ᵥ v = 0 → l ⬝ᵥ v = 0 → ∀ h, T h y = T i v → α h = 0

end
end Length39.Four.Relations

namespace Length39.Four.Relations.Pole
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
variable {K : Type*} [Field K] {H : Type*} [AddCommGroup H] [Module K H]
variable {T : H →ₗ[K] End K (V K)} {f y b l : V K} {α : Dual K H} {i : H}
variable (P : Pole T f y b l α i)
include P

theorem kernel (h : H) (z : T h y = 0) : α h = 0 := P.van 0
  (dotProduct_zero _) (dotProduct_zero _) h (z.trans (map_zero _).symm)

theorem line (v : V K) (hv : f ⬝ᵥ v = 0) (hl : l ⬝ᵥ v = 0) :
    ∃ h, α h = 0 ∧ T i v = T h y := by
  obtain ⟨h,e⟩ := P.plane v hv
  exact ⟨h,P.van v hv hl h e,e.symm⟩

end Length39.Four.Relations.Pole

