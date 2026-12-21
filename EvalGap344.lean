module

public import Evaluate344
public import Single344

@[expose] public section

/-! Evaluating at a single direction bounds the dimension of the full dual span. -/
namespace Rect33
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}

local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _

abbrev origin (a : Rect K I) (η : V K) : Submodule K (Double K) :=
  (probes a η).range ⊔ (diagonal K).range

theorem origin_bound (u : Three K) (un : u ≠ 0) :
    finrank K ((origin a η).map (ev u)) ≤
      2 * finrank K (normalizedRead a η u).range + 4 := by
  apply quotient_bound u un
  rintro _ ⟨F,hF,rfl⟩
  obtain ⟨_,⟨R,rfl⟩,_,⟨s,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hF
  exact ⟨R,s,fun x => rfl⟩

variable [IsAlgClosed K] (hr : Fintype.card I = 32) (n : Normal a η)
    (z : 7 ≤ finrank K (Z a η))
include hr n z

theorem origin_size :
    finrank K (origin a η) = 3 * finrank K (planeValues a η) + 4 := by
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (K:=K) (V:=Double K)
    (probes a η).range (diagonal K).range
  rw [(high_span hr n z).2.2,finrank_bot,add_zero,LinearMap.finrank_range_of_inj diagonal_inj,
    probe_size,show finrank K (V K) = 4 by simp [V]] at eq
  exact eq

theorem gap_bound (u : Three K) (un : u ≠ 0) :
    12 + 3 * finrank K (planeValues a η) ≤
    finrank K (dualTest a η).range + 2 * finrank K (normalizedRead a η u).range +
      finrank K (a.toCoefficients.supportedTests (missing a η u)) := by
  have sub : origin a η ≤ (dualTest a η).range := by
    apply sup_le probes_sub
    rintro _ ⟨s,rfl⟩
    exact diagonal_mem n.nonzero s
  have b := on_subspace (K:=K) (X:=Double K) (Y:=V K →ₗ[K] Three K) (ev u) (origin a η) (dualTest a η).range sub
  rw [origin_size hr n z] at b
  have hi := origin_bound (a:=a) (η:=η) u un
  have lo := eval_lower a η u
  omega

omit hr n z in
theorem drop_five (five : finrank K (planeValues a η) = 5) :
    ∃ u : Three K, u ≠ 0 ∧ finrank K (normalizedRead a η u).range ≤ 3 := by
  by_contra! none
  have nz (u : Three K) (x : V K) (h : normalizedRead a η u x = 0) :
      u = 0 ∨ x = 0 := by
    by_cases e : u = 0
    · exact Or.inl e
    have d := (normalizedRead a η u).finrank_range_add_finrank_ker
    rw [show finrank K (V K) = 4 by simp [V]] at d
    have low := none u e
    have zero := Submodule.finrank_eq_zero.mp (show finrank K (normalizedRead a η u).ker = 0 by omega)
    exact Or.inr (LinearMap.ker_eq_bot'.mp zero _ h)
  have bad := Rank334.Pencil.bound (r:=4) five (normalizedRead a η) nz
  simp [Three] at bad

theorem five_full (safe : GenericDeletion a η) (five : finrank K (planeValues a η) = 5) :
    finrank K (dualTest a η).range = 20 := by
  obtain ⟨u,un,drop⟩ := drop_five five
  have gap := gap_bound hr n z u un
  have d := one_off a η hr n z safe u un (missing a η u) (fun _ hi => hi)
  have hi := dual_upper (a:=a) n.nonzero hr
  omega

end
end Rect33

#print axioms Rect33.gap_bound
#print axioms Rect33.five_full

