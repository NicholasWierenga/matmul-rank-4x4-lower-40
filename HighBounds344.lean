module

public import EvalGap344
public import Except344

@[expose] public section

/-! Four column maps force at least eighteen dual dimensions.
At equality the evaluation loses no extra dimensions outside the readings. -/
namespace Rect33
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}
local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _

theorem lossless {X Y : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] (f : X →ₗ[K] Y)
    (U W : Submodule K X) (sub : U ≤ W)
    (eq : finrank K W + finrank K (U.map f) ≤ finrank K (W.map f) + finrank K U)
    (x : X) (hx : x ∈ W) (zero : f x = 0) : x ∈ U := by
  let A := U ⊔ Submodule.span K {x}
  have subA : A ≤ W := sup_le sub ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
  have image : A.map f = U.map f := by
    rw [show A = U ⊔ Submodule.span K {x} from rfl,Submodule.map_sup,Submodule.map_span,
      Set.image_singleton,zero,Submodule.span_zero_singleton,sup_bot_eq]
  have cap := on_subspace f A W subA
  rw [image] at cap
  have le : A ≤ U := (Submodule.eq_of_le_of_finrank_le
    (show U ≤ A from le_sup_left) (by omega)).ge
  exact le (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))

variable [IsAlgClosed K] (hr : Fintype.card I = 32) (n : Normal a η)
    (z : 7 ≤ finrank K (Z a η))

theorem drop_four (four : finrank K (planeValues a η) = 4)
    (H : Submodule K (Three K)) (d : finrank K H = 2) :
    ∃ u ∈ H, u ≠ 0 ∧ finrank K (normalizedRead a η u).range ≤ 3 := by
  by_contra! none
  let B := (normalizedRead a η).domRestrict H
  have nz (x : V K) (u : H) (h : B.flip x u = 0) : x = 0 ∨ u = 0 := by
    by_cases e : u.val = 0
    · exact Or.inr (Subtype.ext e)
    have d := (normalizedRead a η u.val).finrank_range_add_finrank_ker
    rw [show finrank K (V K) = 4 by simp [V]] at d
    have low := none u.val u.property e
    have zero := Submodule.finrank_eq_zero.mp
      (show finrank K (normalizedRead a η u.val).ker = 0 by omega)
    exact Or.inl (LinearMap.ker_eq_bot'.mp zero _ h)
  have size : finrank K (V K) = finrank K (planeValues a η) := by rw [four];simp [V]
  have bad := finrank_right_le_one_of_nonsingular_bilinear size B.flip nz
  omega

include hr n z
theorem four_lower (four : finrank K (planeValues a η) = 4) :
    18 ≤ finrank K (dualTest a η).range := by
  obtain ⟨H,d,ok⟩ := nonsupport a η hr n z
  obtain ⟨u,hu,un,small⟩ := drop_four four H d
  have gap := gap_bound hr n z u un
  rw [four,ok u hu un,finrank_bot] at gap
  omega

theorem exact_gap (u : Three K) (un : u ≠ 0)
    (eq : finrank K (dualTest a η).range + 2 * finrank K (normalizedRead a η u).range +
      finrank K (a.toCoefficients.supportedTests (missing a η u)) ≤
      12 + 3 * finrank K (planeValues a η)) (F : Double K)
    (hF : F ∈ (dualTest a η).range) (zero : F u = 0) :
    F ∈ origin a η := by
  have sub : origin a η ≤ (dualTest a η).range := by
    apply sup_le probes_sub
    rintro _ ⟨s,rfl⟩
    exact diagonal_mem n.nonzero s
  refine lossless (K:=K) (X:=Double K) (Y:=V K →ₗ[K] Three K)
    (ev u) (origin a η) (dualTest a η).range sub ?_ F hF zero
  rw [origin_size hr n z]
  have lo := eval_lower a η u
  have hi := origin_bound (a:=a) (η:=η) u un
  omega

end
end Rect33

#print axioms Rect33.four_lower
#print axioms Rect33.exact_gap

