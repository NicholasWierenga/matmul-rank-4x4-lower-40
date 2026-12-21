module

public import FiveSymmetric40
public import NoPlaneFive
public import PencilSix40

@[expose] public section

/-! The plane killed by the projected pencil uses at most sixteen
product dimensions. Equality requires no omitted coordinate. -/

namespace Length39.FiveFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u v : P3 K}
variable {S T : Set (V K)} {b f x y : V K} {R : Test K}

section
variable (a : Square K I)

variable (η : V K) (J : Chart K)
variable (d : D3 a η J)
theorem plane_cap [IsAlgClosed K] (rect : RectBound K 3 33) (R : Test K) (f : V K) (rd : Ready a η J R f)
    (hr : Fintype.card I = 39) (hd : d ≠ 0)
    (u v : P3 K) (ind : Independent u v) (hu : raw a η J d u = 0)
    (hv : raw a η J d v = 0) :
    finrank K (A2 a η J u v) ≤ 16 ∧ (finrank K (A2 a η J u v) = 16 → omitted a η J u v = ∅) := by
  classical
  have hdim := Small.extra_dim a η J d rect R f rd hr hd u ind.nx hu
  have ho := extra_orth a η J d u v hu hv
  have hsup := Submodule.finrank_mono ho
  rw [finrank_coordinateOrthogonal,hr] at hsup
  have hle := intersection_bound a η J d rd.core.hη
  have hk := (Submodule.finrank_map_le a.toCoefficients.gamma (projectedFiber a η J d)).trans
    (fiber_bound a η J d R rd.core.hR u v ind hu hv)
  have hlo := Submodule.finrank_mono hle
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (extraTest a η J d).range
    a.toCoefficients.gamma.range
  rw [a.finrank_range_gamma,Fintype.card_fin,hdim] at hs
  change finrank K (sumSpace a η J d) +
    finrank K ↥((extraTest a η J d).range ⊓ a.toCoefficients.gamma.range :
      Submodule K (I → K)) = 12+4*4 at hs
  refine ⟨by omega,?_⟩
  intro eq
  have eq1 : sumSpace a η J d = coordinateOrthogonal (A2 a η J u v) := by
    apply Submodule.eq_of_le_of_finrank_le ho
    rw [finrank_coordinateOrthogonal,hr]
    omega
  have eq2 : (extraTest a η J d).range ⊓ a.toCoefficients.gamma.range =
      (projectedFiber a η J d).map a.toCoefficients.gamma := by
    apply Submodule.eq_of_le_of_finrank_le hle
    omega
  have fiber : (projectedFiber a η J d).map a.toCoefficients.gamma ≤
      (extraTest a η J d).range := eq2.symm.le.trans inf_le_left
  apply Set.eq_empty_of_forall_notMem
  intro i hi
  have mem : Pi.single i 1 ∈ sumSpace a η J d := by
    rw [eq1]
    have sub : A2 a η J u v ≤ (LinearMap.proj i : (I → K) →ₗ[K] K).ker := by
      apply Submodule.mul_le.mpr
      intro x hx y _
      have hl : M2 a η J u v ≤ (LinearMap.proj i : (I → K) →ₗ[K] K).ker := by
        apply Submodule.span_le.mpr
        intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl|h
        · exact hi.1
        · rw [Set.mem_singleton_iff.mp h]; exact hi.2
      change x i * y i = 0
      rw [show x i = 0 from hl hx,zero_mul]
    intro y hy
    change y ⬝ᵥ (Pi.single i 1) = 0
    rw [dotProduct_single,mul_one]
    exact sub hy
  obtain ⟨_,⟨A,rfl⟩,_,⟨C,rfl⟩,he⟩ := Submodule.mem_sup.mp mem
  have hc := unit_fiber a η J d rd.core.hη rd.core.hreg u ind.nx hu rd.core.h1 i A C he
  apply no_unit a η J d f rd.hf rd.hw fiber i
  rw [← he]
  exact Submodule.add_mem _ ⟨A,rfl⟩ (fiber ⟨C,hc,rfl⟩)

end

end
end Length39.FiveFour

#print axioms Length39.FiveFour.plane_cap
