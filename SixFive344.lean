module

public import SixMass344

@[expose] public section

/-! Five active parameters determine the first conic. -/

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

theorem on_iff (i : I) :
    h.onConic i ↔ rectWord a η h.t.p i * rectWord a η h.t.r i = rectWord a η h.t.q i ^ 2 := by
  unfold onConic labelY labelX
  rw [div_pow,div_eq_div_iff (h.live i) (pow_ne_zero 2 (h.live i))]
  have ne := h.live i
  constructor
  · intro e
    apply mul_left_cancel₀ ne
    linear_combination e
  intro e
  linear_combination rectWord a η h.t.p i * e

open Polynomial

theorem quadratic (u : Three K) :
    ∃ P : Polynomial K, P.natDegree ≤ 2 ∧ ∀ i, h.onConic i →
      rectWord a η u i = rectWord a η h.t.p i * P.eval (h.labelX i) := by
  obtain ⟨x,y,z,rfl⟩ := h.t.span u
  refine ⟨C x + C y * Polynomial.X + C z * Polynomial.X^2,?_,?_⟩
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_add_le _ _).trans
        (max_le (by simp) (natDegree_mul_le.trans (by simp)))
    exact natDegree_mul_le.trans (by simp)
  intro i hi
  have q := congrFun h.readX i
  rw [Pi.mul_apply] at q
  have r : rectWord a η h.t.r i = rectWord a η h.t.p i * h.labelX i ^ 2 := by
    rw [← show h.labelY i = _ from hi,mul_comm]
    exact (div_mul_cancel₀ _ (h.live _)).symm
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,eval_add,
    eval_mul,eval_C,eval_X,eval_pow,q,r]
  ring

namespace Spec

variable [IsAlgClosed K] [CharZero K]
variable {h : Chart a η} (s : Spec h)

include s in
theorem five : ∃ b : Option (Fin 4) → I,
    (∀ j, b j ∈ liveSet a η) ∧ Function.Injective (fun j => h.labelX (b j)) := by
  obtain ⟨k,hk,pk⟩ := s.first_plain
  let b := fun j : Option (Fin 4) => j.elim k (fun l => Classical.choose (s.populates l))
  have mem (j) : b (some j) ∈ h.slots (s.c j) := Classical.choose_spec (s.populates j)
  have e (j) : h.labelX (b (some j)) = s.c j := (mem j).2
  refine ⟨b,?_,?_⟩
  · rintro (_|j)
    · exact hk
    exact (pair (s.root j) s.hr s.nz).2 (mem j)
  rintro (_|i) (_|j) he
  · rfl
  · exact (pk j ((e j).symm.trans he.symm)).elim
  · exact (pk i ((e i).symm.trans he)).elim
  exact congrArg some (s.inj ((e i).symm.trans (he.trans (e j))))

include s in
theorem extend_conic (x y z : Three K)
    (live : ∀ i ∈ liveSet a η, rectWord a η x i * rectWord a η z i = rectWord a η y i ^ 2)
    (i : I) (hi : h.onConic i) :
    rectWord a η x i * rectWord a η z i = rectWord a η y i ^ 2 := by
  obtain ⟨b,hb,inj⟩ := s.five
  obtain ⟨P,dP,hP⟩ := h.quadratic x
  obtain ⟨Q,dQ,hQ⟩ := h.quadratic y
  obtain ⟨R,dR,hR⟩ := h.quadratic z
  let F := P * R - Q * Q
  have degree : F.natDegree ≤ 4 := by
    exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add dP dR)) (natDegree_mul_le.trans (Nat.add_le_add dQ dQ)))
  have eval (j : I) (hj : h.onConic j) :
      rectWord a η x j * rectWord a η z j - rectWord a η y j ^ 2 =
      rectWord a η h.t.p j ^ 2 * F.eval (h.labelX j) := by
    rw [hP j hj,hQ j hj,hR j hj]
    simp only [F,eval_sub,eval_mul]
    ring
  have vanish (j) : F.eval (h.labelX (b j)) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero 2 (h.live (b j)))
    rw [← eval _ (h.active_on _ (hb j)),live _ (hb j),sub_self]
  have zero := eq_zero_of_natDegree_lt_card_of_eval_eq_zero F inj vanish
    (by rw [Fintype.card_option,Fintype.card_fin];omega)
  apply sub_eq_zero.mp
  rw [eval _ hi,zero,eval_zero,mul_zero]

end Spec

end Chart
end
end Rect33.Low.Six

#print axioms Rect33.Low.Six.Chart.Spec.extend_conic

