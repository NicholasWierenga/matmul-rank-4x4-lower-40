module

public import SixSlots344
public import SixCoords344

@[expose] public section

/-! Fix one label for each root and the finite incidence data.
The roots then have the same row lines and direction lines at
any other realization of the same data. -/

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

abbrev Key (I : Type*) := (Fin 4 → I) × Set I × Set I × Set (I × I)

namespace Spec
variable [IsAlgClosed K] [CharZero K]
variable {h : Chart a η} (s : Spec h)

def key : Key I :=
  (fun j => Classical.choose (s.populates j),liveSet a η,
    {i | h.onConic i},{p | h.labelX p.1 = h.labelX p.2})

theorem picked (j : Fin 4) : s.key.1 j ∈ h.slots (s.c j) :=
  Classical.choose_spec (s.populates j)

section Match
variable {c c' : I → Kˣ} {θ : V K}
variable {h : Chart (a.rescale c) η} {h' : Chart (a.rescale c') θ}
variable {s : Spec h} {s' : Spec h'} (eq : s.key = s'.key)
include eq

theorem agrees (j : Fin 4) :
    ∃ d : K, d ≠ 0 ∧ ∀ u, s'.lam j u = d * s.lam j u := by
  let i := s.key.1 j
  have hi : i ∈ h.slots (s.c j) := s.picked j
  have hi' : i ∈ h'.slots (s'.c j) := by unfold i; rw [eq];exact s'.picked j
  have e (u) : rectWord (a.rescale c') θ u i =
      rectWord (a.rescale c') θ h.t.p i * s.lam j u := by
    have b := s.slot_value j i hi θ u
    rw [scaled_word,scaled_word,mul_assoc] at b
    rw [scaled_word,scaled_word,mul_assoc,mul_left_cancel₀ (Units.ne_zero _) b]
  have rel (u) : s'.lam j u = s'.lam j h.t.p * s.lam j u := by
    apply mul_left_cancel₀ (h'.live i)
    rw [← mul_assoc,← s'.at_slot _ hi',← s'.at_slot _ hi',e u]
  refine ⟨_,?_,rel⟩
  intro z
  have b := rel h'.t.p
  rw [s'.lam_base,z,zero_mul] at b
  exact one_ne_zero b

theorem keeps {v : Axes K} (hv : s.Aligned v) : s'.Aligned v := by
  intro j
  obtain ⟨d,dn,hd⟩ := agrees eq j
  obtain ⟨b,bn,hb⟩ := hv j
  exact ⟨d*b,mul_ne_zero dn bn,fun x => by rw [hd,hb,mul_assoc]⟩

omit eq in
theorem row_line (j : Fin 4) (i : I) (hi : i ∈ h.slots (s.c j)) (g : V K) :
    g ᵥ* a.V i ∈ Submodule.span K {s.B j} := by
  have mem : s.B j ∈ (minus h.X (s.c j)).ker := by
    rw [LinearMap.mem_ker,subtract,s.eigen,sub_self]
  have line := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr mem)
    ((ray_dim h.cyc _).trans_eq (finrank_span_singleton (s.B.ne_zero j)).symm)
  rw [line]
  exact (mem_matricesInto _ _).mp (full_rows (s.root j) i hi) ⟨g,rfl⟩

theorem same_row (j : Fin 4) : s'.B j ∈ Submodule.span K {s.B j} := by
  let i := s.key.1 j
  have hi : i ∈ h.slots (s.c j) := s.picked j
  have hi' : i ∈ h'.slots (s'.c j) := by unfold i;rw [eq];exact s'.picked j
  have nz := h.rows_live i (s.nz i)
  obtain ⟨y,hy⟩ := DFunLike.ne_iff.mp nz
  have ne : y.val ᵥ* a.V i ≠ 0 := hy
  obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp (row_line (s:=s') j i hi' y.val)
  have dn : d ≠ 0 := by intro e;rw [e,zero_smul] at hd;exact ne hd.symm
  exact (Submodule.smul_mem_iff _ dn).mp (hd.symm ▸ row_line (s:=s) j i hi y.val)

theorem change_action (u : Three K) (z : V K) :
    h'.action u z = h.action u (h'.action h.e z) := by
  have e : h'.action u = (h.action u).comp (h'.action h.e) := by
    apply s'.B.ext
    intro j
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (same_row eq j)
    obtain ⟨d,_,hd⟩ := agrees eq j
    have b : h.action u (s'.B j) = s.lam j u • s'.B j := by
      rw [← hc,map_smul,s.eigen_row,smul_comm]
    rw [LinearMap.comp_apply,s'.eigen_row j u,s'.eigen_row j h.e,map_smul,b,hd,hd,
      h.base,s.lam_base,mul_one,mul_smul]
  exact DFunLike.congr_fun e z

theorem change_test (z : V K) :
    h'.testAt z = h.testAt (h'.action h.e z) := by
  apply rowLinearEquiv.injective
  rw [rowLinearEquiv_apply,rowLinearEquiv_apply]
  apply LinearMap.ext
  intro u
  rw [vecMulLinear_apply,vecMulLinear_apply,h'.test_row,h.test_row,change_action eq u]

end Match
end Spec

end Chart
end
end Rect33.Low.Six

#print axioms Rect33.Low.Six.Chart.Spec.change_test
