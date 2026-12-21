module

public import Rays334
public import Conic334

@[expose] public section

/-! A common cross-ratio is impossible. Use a non-simple residual
first coefficient and choose a nonzero column mapping to the
intersection of the two numerator lines. If the image is zero, the
residual family has a common kernel. Otherwise the double zero forces
every residual coefficient to map this column to the same plane. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [Infinite K]

theorem line_if_zero (U V : P K →ₗ[K] S K)
    (z : ∀ x, V x 3 = 0) (η : P K) (un : botRatio (U η) ≠ 0)
    (regular : Function.Injective (V η))
    (h : ∀ x, topRatio (U x) * botRatio (V x) = topRatio (V x) * botRatio (U x))
    (x : P K) (hx : U x = 0) : V x ∈ Submodule.span K {V η} := by
  apply conic_line (V η) (V x) regular (z η) (z x)
  intro t
  have g := h (η + t • x)
  rw [map_add,map_smul,hx,smul_zero,add_zero,map_add,map_smul] at g
  apply mul_right_cancel₀ un
  linear_combination botRatio (V η) * (-g) + botRatio (V η + t • V x) * h η

theorem kernel_transfer (U V : P K →ₗ[K] S K)
    (zu : ∀ x, U x 3 = 0) (zv : ∀ x, V x 3 = 0) (η : P K)
    (ui : Function.Injective (U η)) (vi : Function.Injective (V η))
    (heavy : (∀ y, U y ∈ Submodule.span K {U η}) → False)
    (h : ∀ x, topRatio (U x) * botRatio (V x) = topRatio (V x) * botRatio (U x))
    (x : P K) (hx : U x = 0) : V x = 0 := by
  by_contra vx
  have un := bot_ne _ ui (zu η)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (line_if_zero U V zv η un vi h x hx)
  have cn : c ≠ 0 := by
    intro ce
    rw [ce,zero_smul] at hc
    exact vx hc.symm
  have vn : botRatio (V x) ≠ 0 := by
    rw [← hc]
    have pn := bot_ne _ vi (zv η)
    rw [show botRatio (c • V η) = c^2 * botRatio (V η) by
      simp only [botRatio,Pi.smul_apply,smul_eq_mul];ring]
    exact mul_ne_zero (pow_ne_zero _ cn) pn
  have prop (y : P K) :
      topRatio (U y) * botRatio (V x) = botRatio (U y) * topRatio (V x) := by
    apply ratio_limit (V y) (V x)
    intro r
    have q := h (y+r • x)
    rw [map_add,map_smul,hx,smul_zero,add_zero,map_add,map_smul] at q
    exact q.trans (mul_comm _ _)
  apply heavy
  intro y
  apply conic_line (U η) (U y) ui (zu η) (zu y)
  intro r
  have g := prop (η+r • y)
  rw [map_add,map_smul] at g
  apply mul_right_cancel₀ vn
  linear_combination botRatio (U η) * g - botRatio (U η + r • U y) * prop η

variable (a : Alg K I) (t : Fin 4 → a.PhysicalAtom)
    (f : LastFrame a t) (e : FirstFrame a t)

include f in
theorem impossible (hr : Fintype.card I = 26) (η : P K)
    (reg : ∀ i, Residual a t i → Function.Injective (ray a t e i η))
    (ratio : ∀ i j, Residual a t i → Residual a t j → ∀ x,
      topRatio (ray a t e i x) * botRatio (ray a t e j x) =
      topRatio (ray a t e j x) * botRatio (ray a t e i x)) : False := by
  obtain ⟨i,hi⟩ := heavy a hr
  have ir : Residual a t i := by
    intro j hj
    have h := ((t j).ranks_eq_one hj).1
    omega
  obtain ⟨x,xn,xe,xz⟩ := corner a t e i
  have van (j : I) (hj : Residual a t j) : ray a t e j x 2 = 0 := by
    by_cases z : ray a t e i x 0 = 0
    · have h0 : ray a t e i x = 0 := by
        funext k
        fin_cases k
        · exact z
        · exact xe.symm.trans z
        · exact xz
        rfl
      rw [kernel_transfer (ray a t e i) (ray a t e j) (fun _ => rfl) (fun _ => rfl)
        η (reg i ir) (reg j hj) (heavy_ray a t e i hi η) (ratio i j ir hj) x h0]
      rfl
    apply corner_zero (ray a t e i η) (ray a t e j x) (ray a t e i x) (ray a t e j η)
      xe xz z ((reg j hj).ne (by decide))
    · exact (ratio i j ir hj η).trans (mul_comm _ _)
    intro r
    have g := ratio i j ir hj (x + r • η)
    rw [map_add,map_smul,map_add,map_smul] at g
    exact g.trans (mul_comm _ _)
  have vz := residual_test a t f 0 x (e.v 2) xn (e.pair 0 2 (by decide)) van
  apply e.regular 2
  rw [vz,map_zero]

end
end Rank334

#print axioms Rank334.impossible
