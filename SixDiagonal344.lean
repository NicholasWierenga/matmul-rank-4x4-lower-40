module

public import SixFactor344

@[expose] public section

/-! Equal cross-ratios for a surjective linear image force every
other image to preserve the three diagonal lines of the frame. -/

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

def AxisPreserving (P Q : V K →ₗ[K] Three K) : Prop :=
  (∀ w, P w 0 = 0 → P w 2 = P w 1 → Q w 0 = 0 ∧ Q w 2 = Q w 1) ∧
  (∀ w, P w 1 = 0 → P w 2 = P w 0 → Q w 1 = 0 ∧ Q w 2 = Q w 0) ∧
  (∀ w, P w 2 = 0 → P w 0 = P w 1 → Q w 2 = 0 ∧ Q w 0 = Q w 1)

theorem axis_map [Infinite K] {P Q : V K →ₗ[K] Three K}
    (sur : Function.Surjective P) (good : regular (Q η))
    (same : ∀ x, num (P x) * den (Q x) = den (P x) * num (Q x)) :
    AxisPreserving P Q := by
  let p (i : Fin 3) := (LinearMap.proj i).comp P
  let q (i : Fin 3) := (LinearMap.proj i).comp Q
  obtain ⟨a,ha⟩ := sur (xyz 0 1 1)
  obtain ⟨b,hb⟩ := sur (xyz 1 0 1)
  obtain ⟨c,hc⟩ := sur (xyz 1 1 0)
  obtain ⟨d,hd⟩ := sur (xyz 0 0 1)
  obtain ⟨e,he⟩ := sur (xyz 1 0 0)
  obtain ⟨g0,g1,g2,g21,g20,g01⟩ := good
  refine ⟨?_,?_,?_⟩ <;> intro w hw ew
  · have eq := axis (p 0) (p 2 - p 1) (p 1) (p 2 - p 0) (q 0) (q 2 - q 1)
      a d η (by simp [p,ha,xyz]) (by simp [p,ha,xyz]) (by simp [p,ha,xyz])
      (by simp [p,ha,xyz]) (by simp [p,hd,xyz]) (by simp [p,hd,xyz])
      g0 (sub_ne_zero.mpr g21)
      (fun z hz => (same z).symm.trans (mul_eq_zero_of_left hz _)) w hw (sub_eq_zero.mpr ew)
    exact ⟨eq.1,sub_eq_zero.mp eq.2⟩
  · have eq := axis (p 1) (p 2 - p 0) (p 0) (p 2 - p 1) (q 1) (q 2 - q 0)
      b d η (by simp [p,hb,xyz]) (by simp [p,hb,xyz]) (by simp [p,hb,xyz])
      (by simp [p,hb,xyz]) (by simp [p,hd,xyz]) (by simp [p,hd,xyz])
      g1 (sub_ne_zero.mpr g20)
      (fun z hz => (same z).trans (mul_eq_zero_of_left hz _)) w hw (sub_eq_zero.mpr ew)
    exact ⟨eq.1,sub_eq_zero.mp eq.2⟩
  have dif (x : Three K) : num x - den x = x 2 * (x 0 - x 1) := by unfold num den; ring
  have kill (z : V K) (hz : P z 2 * (P z 0 - P z 1) = 0) :
      num (P z) * (Q z 2 * (Q z 0 - Q z 1)) = 0 := by
    rw [← dif] at hz ⊢
    rw [mul_sub,same,sub_eq_zero.mp hz,sub_self]
  have eq := axis (p 2) (p 0 - p 1) (p 0) (p 2 - p 1) (q 2) (q 0 - q 1)
    c e η (by simp [p,hc,xyz]) (by simp [p,hc,xyz]) (by simp [p,hc,xyz])
    (by simp [p,hc,xyz]) (by simp [p,he,xyz]) (by simp [p,he,xyz])
    g2 (sub_ne_zero.mpr g01) kill w hw (sub_eq_zero.mpr ew)
  exact ⟨eq.1,sub_eq_zero.mp eq.2⟩


end Chart
end
end Rect33.Low.Six

#print axioms Rect33.Low.Six.Chart.axis_map

