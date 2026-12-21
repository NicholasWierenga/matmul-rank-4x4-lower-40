module

public import SixMatch344
public import SixUniq344
public import SixMass344

@[expose] public section

/-! The root data determine every active first direction. Pick a
different active parameter and cut it out of both pencils. The
resulting symmetric families belong to the same one-dimensional
space even when the normalizing direction changes. -/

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

namespace Spec
variable [IsAlgClosed K] [CharZero K]
variable {c c' : I → Kˣ} {θ : V K}
variable {h : Chart (a.rescale c) η} {h' : Chart (a.rescale c') θ}
variable {s : Spec h} {s' : Spec h'} (eq : s.key = s'.key)
include eq

theorem live_eq : liveSet (a.rescale c) η = liveSet (a.rescale c') θ :=
  congrArg (fun p => p.2.1) eq

theorem conic_eq (i : I) : h.onConic i ↔ h'.onConic i :=
  Iff.of_eq (congrArg (fun p => i ∈ p.2.2.1) eq)

theorem same_parameters (i k : I) : h.labelX i = h.labelX k ↔ h'.labelX i = h'.labelX k :=
  Iff.of_eq (congrArg (fun p => (i,k) ∈ p.2.2.2) eq)

theorem adapted (t : K) :
    ∃ z : V K, ∀ (u : Three K) (i : I),
      (c' i).val * h.coeff (h.action u z) i =
        (c i).val * (rectWord (a.rescale c') θ u i * h'.word t i) := by
  let w := h'.cut t
  refine ⟨h'.action h.e (h'.action h.e w),?_⟩
  intro u i
  have test : h'.testAt (h'.action u w) =
      h.testAt (h.action u (h'.action h.e (h'.action h.e w))) := by
    rw [change_test eq,h'.act_swap h.e u,change_action eq u]
  have e := congrFun (h'.family_cut t u) i
  rw [Pi.mul_apply] at e
  rw [← e]
  change (c' i).val * (a.rescale c).toCoefficients.gamma
      (h.testAt (h.action u (h'.action h.e (h'.action h.e w)))) i =
    (c i).val * (a.rescale c').toCoefficients.gamma (h'.testAt (h'.action u w)) i
  rw [test,scaled_coeff,scaled_coeff,mul_left_comm]

theorem steady (i : I) (hi : i ∈ liveSet (a.rescale c) η) (u : Three K)
    (van : rectWord (a.rescale c) η u i = 0) : rectWord (a.rescale c') θ u i = 0 := by
  obtain ⟨k,hk,pk,diff⟩ := s.other_plain i
  obtain ⟨z,hz⟩ := adapted eq (h'.labelX k)
  have zero (v) : h.coeff (h.action v z) k = 0 := by
    have b := hz v k
    rw [h'.word_val,sub_self,zero_mul,mul_zero,mul_zero] at b
    exact (mul_eq_zero.mp b).resolve_left (Units.ne_zero _)
  obtain ⟨d,hd⟩ := s.unique k hk pk z zero
  have nz : h'.word (h'.labelX k) i ≠ 0 :=
    (h'.word_support _ _).mpr ⟨(live_eq eq).le hi,fun e => diff ((same_parameters eq _ _).mpr e)⟩
  have b := hz u i
  rw [hd,map_smul,map_smul,Pi.smul_apply,h.family_cut,Pi.mul_apply,van,zero_mul,smul_zero,mul_zero] at b
  exact (mul_eq_zero.mp ((mul_eq_zero.mp b.symm).resolve_left (Units.ne_zero _))).resolve_right nz

theorem steady_raw (i : I) (hi : i ∈ liveSet (a.rescale c) η) (u : Three K)
    (van : rectWord a η u i = 0) : rectWord a θ u i = 0 := by
  have b := steady eq i hi u (by rw [scaled_word,van,mul_zero])
  rw [scaled_word] at b
  exact (mul_eq_zero.mp b).resolve_left (Units.ne_zero _)

end Spec

end Chart
end
end Rect33.Low.Six

#print axioms Rect33.Low.Six.Chart.Spec.steady_raw

