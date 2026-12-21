module

public import SixSpec344

@[expose] public section

/-! Plane coordinates with root directions given by the three
coordinate forms and their sum. -/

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

def side (j : Fin 4) (x : Three K) : K := ![x 0, x 1, x 2, x 0 + x 1 + x 2] j

def xyz (x y z : K) : Three K := ![x,y,z]

abbrev Axes (K : Type*) [Field K] := Three K ≃ₗ[K] Three K

namespace Spec
variable {h : Chart a η} (s : Spec h)

def Aligned (v : Axes K) : Prop :=
  ∀ j, ∃ d : K, d ≠ 0 ∧ ∀ x, s.lam j (v x) = d * side j x

variable [IsAlgClosed K] [CharZero K]
def stem (j k : Fin 4) : Three K :=
  h.t.r - (s.c j + s.c k) • h.t.q + (s.c j * s.c k) • h.t.p

theorem stem_val (j k l : Fin 4) :
    s.lam l (s.stem j k) = (s.c l - s.c j) * (s.c l - s.c k) := by
  simp only [stem,map_add,map_sub,map_smul,s.lam_last,s.lam_mid,s.lam_base,smul_eq_mul]
  ring

theorem make_val (i j k : Fin 4) (ni : i ≠ j) (nk : i ≠ k)
    (tj : (3 : Fin 4) ≠ j) (tk : (3 : Fin 4) ≠ k) :
    ∃ v, s.lam i v ≠ 0 ∧ s.lam j v = 0 ∧ s.lam k v = 0 ∧ s.lam 3 v = 1 := by
  have tn : s.lam 3 (s.stem j k) ≠ 0 := by
    rw [s.stem_val]
    exact mul_ne_zero (sub_ne_zero.mpr (s.inj.ne tj)) (sub_ne_zero.mpr (s.inj.ne tk))
  refine ⟨(s.lam 3 (s.stem j k))⁻¹ • s.stem j k,?_,?_,?_,?_⟩
  · rw [map_smul,smul_eq_mul]
    refine mul_ne_zero (inv_ne_zero tn) ?_
    rw [s.stem_val]
    exact mul_ne_zero (sub_ne_zero.mpr (s.inj.ne ni)) (sub_ne_zero.mpr (s.inj.ne nk))
  · rw [map_smul,s.stem_val j k j,sub_self,zero_mul,smul_zero]
  · rw [map_smul,s.stem_val j k k,sub_self,mul_zero,smul_zero]
  rw [map_smul,smul_eq_mul,inv_mul_cancel₀ tn]

theorem axes : ∃ v : Axes K, s.Aligned v := by
  obtain ⟨a,an,a1,a2,a3⟩ := s.make_val 0 1 2 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨b,bn,b0,b2,b3⟩ := s.make_val 1 0 2 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨c,cn,c0,c1,c3⟩ := s.make_val 2 0 1 (by decide) (by decide) (by decide) (by decide)
  let T : End K (Three K) := (LinearMap.proj 0).smulRight a + (LinearMap.proj 1).smulRight b +
    (LinearMap.proj 2).smulRight c
  have eq (j) (x : Three K) : s.lam j (T x) =
      x 0 * s.lam j a + x 1 * s.lam j b + x 2 * s.lam j c := by
    change s.lam j (x 0 • a + x 1 • b + x 2 • c) = _
    rw [map_add,map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  have e (j : Fin 4) : ∃ d : K, d ≠ 0 ∧ ∀ x, s.lam j (T x) = d * side j x := by
    fin_cases j
    · exact ⟨_,an,fun x => by simp [eq,side,b0,c0,mul_comm]⟩
    · exact ⟨_,bn,fun x => by simp [eq,side,a1,c1,mul_comm]⟩
    · exact ⟨_,cn,fun x => by simp [eq,side,a2,b2,mul_comm]⟩
    exact ⟨1,one_ne_zero,fun x => by simp [eq,side,a3,b3,c3]⟩
  have inj : Function.Injective T := by
    intro x y h
    have same (j) : side j x = side j y := by
      obtain ⟨d,dn,hd⟩ := e j
      exact mul_left_cancel₀ dn (by rw [← hd,← hd,h])
    funext i
    fin_cases i
    · exact same 0
    · exact same 1
    exact same 2
  exact ⟨LinearEquiv.ofBijective T ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩,e⟩

end Spec

end Chart
end
end Rect33.Low.Six

#print axioms Rect33.Low.Six.Chart.Spec.axes
