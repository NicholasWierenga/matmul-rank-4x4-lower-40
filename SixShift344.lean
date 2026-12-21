module

public import SixAxes344

@[expose] public section

/-! Each parameter cutting one label out of the first pencil
corresponds to shifting the cyclic vector by that scalar. -/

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

variable (h : Chart a η)
abbrev cut (t : K) : V K := h.X h.b - t • h.b
abbrev word (t : K) : I → K := h.g.r.val - t • h.g.l.val
def visibleSet (t : K) : Set I := {i | h.word t i ≠ 0}

theorem family_left (u : Three K) :
    h.coeff (h.action u h.b) = rectWord a η u * h.g.l.val := by
  rw [← h.on_left]
  change a.toCoefficients.gamma (h.testAt (Yrect a η h.g.l u h.e)) = _
  rw [h.test_eq _ (Yrect_mem _ _ h.frame.n.nonzero h.g.l u)]
  exact asWord_Yrect _ _

theorem family_right (u : Three K) :
    h.coeff (h.action u (h.X h.b)) = rectWord a η u * h.g.r.val := by
  rw [← h.on_right]
  change a.toCoefficients.gamma (h.testAt (Yrect a η h.g.r u h.e)) = _
  rw [h.test_eq _ (Yrect_mem _ _ h.frame.n.nonzero h.g.r u)]
  exact asWord_Yrect _ _

theorem family_cut (t : K) (u : Three K) :
    h.coeff (h.action u (h.cut t)) = rectWord a η u * h.word t := by
  rw [cut,map_sub,map_smul,map_sub,map_smul,h.family_left,h.family_right,
    word,mul_sub,mul_smul_comm]

theorem word_val (t : K) (i : I) : h.word t i = (h.labelX i - t) * h.g.l.val i := by
  have e := congrFun h.g.step i
  rw [Pi.mul_apply,Pi.mul_apply] at e
  have aux : h.g.r.val i = h.labelX i * h.g.l.val i := by
    rw [labelX,div_mul_eq_mul_div,e,mul_comm, mul_div_cancel_right₀ _ (h.live _)]
  rw [word,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,aux,sub_mul]

theorem word_support (t : K) (i : I) :
    i ∈ h.visibleSet t ↔ i ∈ liveSet a η ∧ h.labelX i ≠ t := by
  change h.word t i ≠ 0 ↔ _
  constructor
  · intro nz
    refine ⟨⟨_,(D a η).sub_mem h.g.r.property ((D a η).smul_mem t h.g.l.property),nz⟩,?_⟩
    intro e
    rw [h.word_val,e,sub_self,zero_mul] at nz
    exact nz rfl
  rintro ⟨⟨w,hw,wn⟩,diff⟩
  rw [h.word_val]
  refine mul_ne_zero (sub_ne_zero.mpr diff) ?_
  intro z
  have e := congrFun h.g.step i
  rw [Pi.mul_apply,Pi.mul_apply,z,mul_zero] at e
  have r := (mul_eq_zero.mp e.symm).resolve_left (h.live i)
  obtain ⟨x,y,e'⟩ := h.g.span h.frame.hd ⟨w,hw⟩
  have e1 : w = x • h.g.l.val + y • h.g.r.val := congrArg Subtype.val e'
  exact wn (by simp [e1,z,r])

namespace Spec
variable {h : Chart a η} (s : Spec h)
def Plain (t : K) : Prop := ∀ j, s.c j ≠ t

variable [IsAlgClosed K] [CharZero K]

theorem b_full (j : Fin 4) : s.l j h.b ≠ 0 := by
  intro e
  have all := h.generate (s.l j).ker
    (fun y hy => by rw [LinearMap.mem_ker,(s.root j).eigen,LinearMap.mem_ker.mp hy,mul_zero]) e
  exact (s.root j).ln (LinearMap.ker_eq_top.mp all)

theorem cut_full {t : K} (plain : s.Plain t) (j : Fin 4) : s.l j (h.cut t) ≠ 0 := by
  rw [cut,map_sub,map_smul,(s.root j).eigen,smul_eq_mul,← sub_mul]
  exact mul_ne_zero (sub_ne_zero.mpr (plain j)) (s.b_full j)

omit [IsAlgClosed K] [CharZero K] in
theorem cut_onto {t : K} (plain : s.Plain t) : Function.Surjective (minus h.X t) := by
  apply LinearMap.injective_iff_surjective.mp
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x e
  apply s.B.ext_elem_iff.mpr
  intro j
  have eq := congrArg (s.l j) e
  rw [subtract,map_sub,map_smul,(s.root j).eigen,smul_eq_mul,← sub_mul,map_zero] at eq
  rw [map_zero]
  exact (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr (plain j))

end Spec

end Chart
end
end Rect33.Low.Six

#print axioms Rect33.Low.Six.Chart.Spec.cut_onto
