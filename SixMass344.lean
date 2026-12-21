module

public import SixShift344
public import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

/-! Deleting any nonroot position from the pencil leaves enough
tests to span the entire second matrix space. -/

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
variable {h : Chart a η} (s : Spec h)

theorem mass {t : K} (plain : s.Plain t) : 16 ≤ (h.visibleSet t).ncard := by
  let S := Submodule.span K (a.V '' h.visibleSet t)
  have all (x : V K) (u v : Three K) :
      vecMulVec x (h.action v (h.action u (h.cut t))) ∈ S := by
    rw [← h.test_row,← vecMulVec_mul]
    apply a.left_mul_mem_span_of_gamma_supported
    intro i hi
    change h.coeff (h.action u (h.cut t)) i = 0
    have z : h.word t i = 0 := by_contra fun e => hi e
    rw [h.family_cut,Pi.mul_apply,z,mul_zero]
  have one (x y : V K) : vecMulVec x y ∈ S := by
    obtain ⟨z,rfl⟩ := s.cut_onto plain y
    let L := S.comap ((vecMulVecBilin K K x).comp (minus h.X t))
    have seq (u v : Three K) := all x u v
    have eq : L = ⊤ := by
      apply h.cyclic
      · change vecMulVec x (h.cut t) ∈ S
        simpa only [h.one,End.one_apply] using seq h.e h.e
      · change vecMulVec x (minus h.X t (h.X h.b)) ∈ S
        rw [← switch]
        have e := seq h.e h.t.q
        rw [h.one,End.one_apply] at e
        exact e
      · change vecMulVec x (minus h.X t (h.X (h.X h.b))) ∈ S
        rw [← switch,← switch]
        exact seq h.t.q h.t.q
      change vecMulVec x (minus h.X t (h.X (h.X (h.X h.b)))) ∈ S
      rw [← switch,← switch,← switch]
      have e := seq h.t.r h.t.q
      rw [h.tail,sq,End.mul_apply] at e
      exact e
    exact (show z ∈ L from eq.ge Submodule.mem_top)
  have top : S = ⊤ := by
    apply top_unique
    intro A _
    have e : A = ∑ q, vecMulVec (Pi.single q 1) (A q) := by
      ext i j
      simp [Matrix.sum_apply,vecMulVec,Pi.single_apply]
    rw [e]
    exact S.sum_mem (fun q _ => one _ _)
  have b : finrank K S ≤ _ := a.rotate.finrank_span_coefficients_le_ncard (h.visibleSet t)
  rw [top,finrank_top,Module.finrank_matrix,Fintype.card_fin,finrank_self] at b
  exact b

theorem ordinary {t : K} (plain : s.Plain t) :
    ∃ i ∈ h.visibleSet t, s.Plain (h.labelX i) := by
  have small : (⋃ j : Fin 4, h.slots (s.c j)).ncard ≤ 8 := by
    apply (Set.ncard_iUnion_le_of_fintype _).trans
    simp [(fun j => (pair (s.root j) s.hr s.nz).1)]
  by_contra! no
  have sub : h.visibleSet t ⊆ ⋃ j : Fin 4, h.slots (s.c j) := by
    intro i hi
    have bad := no i hi
    unfold Plain at bad
    push Not at bad
    obtain ⟨j,hj⟩ := bad
    exact Set.mem_iUnion.mpr ⟨j,h.active_on i ((h.word_support _ _).mp hi).1,hj.symm⟩
  have le := (s.mass plain).trans ((Set.ncard_le_ncard sub).trans small)
  omega

theorem first_plain : ∃ i ∈ liveSet a η, s.Plain (h.labelX i) := by
  obtain ⟨t,ht⟩ := (Set.finite_range s.c).exists_notMem
  obtain ⟨i,hi,ri⟩ := s.ordinary (t:=t) (fun j e => ht ⟨j,e⟩)
  exact ⟨i,((h.word_support _ _).mp hi).1,ri⟩

theorem other_plain (i : I) :
    ∃ k ∈ liveSet a η, s.Plain (h.labelX k) ∧ h.labelX i ≠ h.labelX k := by
  obtain ⟨k,hk,rk⟩ := s.first_plain
  by_cases ne : h.labelX i = h.labelX k
  · obtain ⟨m,hm,rm⟩ := s.ordinary rk
    rw [h.word_support] at hm
    exact ⟨m,hm.1,rm,ne.trans_ne hm.2.symm⟩
  exact ⟨k,hk,rk,ne⟩

include s in
theorem seventeen : 17 ≤ (liveSet a η).ncard := by
  obtain ⟨k,hk,rk⟩ := s.first_plain
  have lt : h.visibleSet (h.labelX k) ⊂ liveSet a η := by
    refine ⟨fun i hi => ((h.word_support _ _).mp hi).1,?_⟩
    intro sub
    exact ((h.word_support _ _).mp (sub hk)).2 rfl
  exact lt_of_le_of_lt (s.mass rk) (Set.ncard_lt_ncard lt)

end Spec

end Chart
end
end Rect33.Low.Six

#print axioms Rect33.Low.Six.Chart.Spec.seventeen
