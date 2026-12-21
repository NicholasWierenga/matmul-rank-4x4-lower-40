module

public import SixRatio344

@[expose] public section

/-! A product of linear forms with the same two zero hyperplanes
vanishes factor by factor on their intersection. -/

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

variable [Infinite K]

theorem vanish_factor (p a b c d : Dual K (V K)) (x : V K)
    (px : p x = 0) (ax : a x ≠ 0) (bx : b x ≠ 0)
    (kill : ∀ y, p y = 0 → a y * b y * (c y * d y) = 0) :
    (∀ y, p y = 0 → c y = 0) ∨ (∀ y, p y = 0 → d y = 0) := by
  by_contra! bad
  obtain ⟨⟨u,pu,cu⟩,v,pv,dv⟩ := bad
  let L (f : Dual K (V K)) := (f.domRestrict p.ker).ker
  let F : Fin 4 → Submodule K p.ker := ![L a,L b,L c,L d]
  have proper (f : Dual K (V K)) (w : V K) (pw : p w = 0) (fw : f w ≠ 0) :
      L f ≠ ⊤ := by
    intro e
    have h : (⟨w,pw⟩ : p.ker) ∈ L f := e.ge Submodule.mem_top
    exact fw h
  have all (i) : F i ≠ ⊤ := by
    fin_cases i
    · exact proper a x px ax
    · exact proper b x px bx
    · exact proper c u pu cu
    exact proper d v pv dv
  obtain ⟨w,hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top F all
  exact mul_ne_zero (mul_ne_zero (show a w.val ≠ 0 from hw 0)
    (show b w.val ≠ 0 from hw 1)) (mul_ne_zero (show c w.val ≠ 0 from hw 2)
    (show d w.val ≠ 0 from hw 3)) (kill w.val w.property)

theorem axis (p q a b c d : Dual K (V K)) (x y t : V K)
    (px : p x = 0) (qx : q x = 0) (ax : a x ≠ 0) (bx : b x ≠ 0)
    (py : p y = 0) (qy : q y = 1) (ct : c t ≠ 0) (dt : d t ≠ 0)
    (kill : ∀ z, p z * q z = 0 → a z * b z * (c z * d z) = 0)
    (w : V K) (pw : p w = 0) (qw : q w = 0) :
    c w = 0 ∧ d w = 0 := by
  have left := vanish_factor p a b c d x px ax bx (fun z hz => kill _ (by rw [hz,zero_mul]))
  have right := vanish_factor q a b c d x qx ax bx (fun z hz => kill _ (by rw [hz,mul_zero]))
  have all (f : Dual K (V K)) (hp : ∀ z, p z = 0 → f z = 0)
      (hq : ∀ z, q z = 0 → f z = 0) : f t = 0 := by
    have e := hq (t - q t • y) (by rw [map_sub,map_smul,qy,smul_eq_mul,mul_one,sub_self])
    rwa [map_sub,map_smul,hp _ py,smul_zero,sub_zero] at e
  rcases left with l|l <;> rcases right with r|r
  · exact (ct (all c l r)).elim
  · exact ⟨l _ pw,r _ qw⟩
  · exact ⟨r _ qw,l _ pw⟩
  exact (dt (all d l r)).elim


end Chart
end
end Rect33.Low.Six

#print axioms Rect33.Low.Six.Chart.axis

