module

public import SixCoords344
public import SixRead344

@[expose] public section

/-! The projected root cross-ratio depends only on the two-dimensional
space of blind readings. No parametrization of a second conic is needed. -/

namespace Rect33.Low.Six
open Matrix Module MMRank Projection44 Rank344 Rank39 Rank38 Square39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] {a : Rect K I} {η : V K}
local instance : AddCommGroup (coordinateHyperplane η) :=
  Submodule.addCommGroup (R:=K) (M:=V K) _
local instance : AddCommGroup (Z a η) :=
  Submodule.addCommGroup (R:=K) (M:=I → K) _
open Rect33.Orbit
namespace Chart

def num (u : Three K) := u 0 * (u 2 - u 1)
def den (u : Three K) := u 1 * (u 2 - u 0)
def regular (u : Three K) : Prop :=
  u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0 ∧ u 2 ≠ u 1 ∧ u 2 ≠ u 0 ∧ u 0 ≠ u 1

namespace Spec

variable [IsAlgClosed K] [CharZero K]
variable {h : Chart a η} (s : Spec h)

def Fit (u : Three K) :=
  ∃ d : Fin 4 → K, (∀ j, d j ≠ 0) ∧
    ∀ x y z, x * u 0 + y * u 1 + z * u 2 = 0 →
      s.Read (fun j => d j * side j (xyz x y z))

theorem fit_of {c : I → Kˣ} {h : Chart (a.rescale c) η} (s : Spec h)
    {v : Axes K} (hv : s.Aligned v) (i : I) (off : ¬ h.onConic i) :
    s.Fit (coeffMap a v i η) := by
  obtain ⟨d,dn,r⟩ := s.read_weight _ hv i off
  refine ⟨d,dn,?_⟩
  intro x y z he
  apply r
  rw [scaled_word,coeff_word,he,mul_zero]

theorem fit_regular {u : Three K} (hf : s.Fit u) : regular u := by
  obtain ⟨d,dn,r⟩ := hf
  have test (x y z : K) (a b c : Fin 4) (ne : a ≠ b)
      (ha : side a (xyz x y z) = 0) (hb : side b (xyz x y z) = 0)
      (hc : side c (xyz x y z) ≠ 0) :
      x * u 0 + y * u 1 + z * u 2 ≠ 0 := by
    intro e
    exact mul_ne_zero (dn c) hc (s.read_zero (r x y z e) ne
      (by simp only [ha,mul_zero]) (by simp only [hb,mul_zero]) c)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa using test 1 0 0 1 2 0 (by decide) rfl rfl one_ne_zero
  · simpa using test 0 1 0 0 2 1 (by decide) rfl rfl one_ne_zero
  · simpa using test 0 0 1 0 1 2 (by decide) rfl rfl one_ne_zero
  · intro e
    apply test 0 1 (-1) 0 3 1 (by decide) rfl (by simp [side,xyz]) one_ne_zero
    simp [e]
  · intro e
    apply test 1 0 (-1) 1 3 0 (by decide) rfl (by simp [side,xyz]) one_ne_zero
    simp [e]
  intro e
  apply test 1 (-1) 0 2 3 0 (by decide) rfl (by simp [side,xyz]) one_ne_zero
  simp [e]

theorem fit_ratio {u v : Three K} (hu : s.Fit u) (hv : s.Fit v) :
    num u * den v = den u * num v := by
  obtain ⟨d,dn,r⟩ := hu
  obtain ⟨e,en,t⟩ := hv
  have A := s.read_cross (r (u 2) 0 (-u 0) (by ring)) (t (v 2) 0 (-v 0) (by ring))
    (j:=1) (k:=3) (by decide) (by simp [side,xyz]) (by simp [side,xyz]) 2
  have B := s.read_cross (r 0 (u 2) (-u 1) (by ring)) (t 0 (v 2) (-v 1) (by ring))
    (j:=0) (k:=3) (by decide) (by simp [side,xyz]) (by simp [side,xyz]) 2
  simp [side,xyz] at A B
  apply mul_left_cancel₀ (mul_ne_zero (en 3) (dn 2))
  unfold num den
  linear_combination (v 1 * (u 2 - u 1)) * A - (v 0 * (u 2 - u 0)) * B

end Spec

end Chart
end
end Rect33.Low.Six

#print axioms Rect33.Low.Six.Chart.Spec.fit_ratio
