module

public import SimpleDrop344
public import Rays344

@[expose] public section

/-! Five-dimensional column response contradicts the one-window incidence bound. -/
namespace Rect33
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
open scoped Classical
variable {a : Rect K I} {η : V K}

local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _

variable [IsAlgClosed K] (hr : Fintype.card I = 32) (n : Normal a η)
    (z : 7 ≤ finrank K (Z a η)) (safe : GenericDeletion a η)
    (five : finrank K (planeValues a η) = 5)
include hr n z safe five

theorem regular_five : Five.Regular (normalizedRead a η) := by
  refine ⟨five,cap_read n z,?_,fun _ _ un bn e => drop_span hr n z safe five un bn e⟩
  intro p pn
  obtain ⟨H,dH,avoid⟩ := nonsupport a η hr n z
  have hp := Five.hyperplane_dim p pn
  rw [show finrank K (Three K) = 3 by simp [Three]] at hp
  have rank := Submodule.finrank_sup_add_finrank_inf_eq H p.ker
  have hi := (H ⊔ p.ker : Submodule K (Three K)).finrank_le
  rw [show finrank K (Three K) = 3 by simp [Three]] at hi
  have low : 1 ≤ finrank K (H ⊓ p.ker : Submodule K (Three K)) := by omega
  obtain ⟨v,hv,vn⟩ := (H ⊓ p.ker : Submodule K (Three K)).ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp low)
  refine ⟨v,hv.2,LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)⟩
  intro b hb
  by_contra bn
  have h := (gap_drop hr n z safe five
    (show Five.Drop (normalizedRead a η) v from ⟨vn,b,bn,hb⟩)).1
  rw [avoid v hv.1 vn,finrank_bot] at h
  omega

theorem exclude_five : False := by
  obtain ⟨u,un,drop⟩ := drop_five five
  have d := (normalizedRead a η u).finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at d
  obtain ⟨b,hb,bn⟩ := (normalizedRead a η u).ker.ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (show 1 ≤ finrank K (normalizedRead a η u).ker by omega))
  have hit := LinearMap.mem_ker.mp hb
  obtain ⟨p,pn,_,hC⟩ := dropped_test hr n z safe five un bn hit
  let C := vecMulVec p b
  let G := support a C
  have miss (i : I) (hi : i ∈ G) : rectWord a η u i = 0 :=
    support_le a (missing a η u) C hC hi
  let m := fun i : G => labelForm a η i.val
  let W := fun i : G => output a i.val
  have low : 6 ≤ Fintype.card G := by
    rw [Set.fintypeCard_eq_ncard]
    exact six_simple a η hr n p b pn bn
  have data : Five.Labels (normalizedRead a η) u b m W := by
    refine ⟨regular_five hr n z safe five,un,bn,hit,?_,?_,?_,?_,?_,?_⟩
    · obtain ⟨t,ht⟩ := a.exists_normalizing_row η n.nonzero n.one
      exact ⟨t,fun i => ht i.val⟩
    · exact fun i => (label_eval a η u i.val).trans (miss _ i.property)
    · intro i he
      apply i.property
      change a.toCoefficients.gamma (vecMulVec p b) i.val = 0
      rw [gamma_at,show output a i.val = 0 from he,LinearMap.zero_apply,dotProduct_zero]
    · intro i j same c he
      exact Subtype.ext (unique_generator hr n z safe five un i.val j.val
        (miss _ i.property) (miss _ j.property) same c he)
    · exact along_count a η u un n hr G miss
    · intro i
      exact (gap_drop hr n z safe five
        (show Five.Drop (normalizedRead a η) u from ⟨un,b,bn,hit⟩)).2 i.val (miss _ i.property)
  exact Five.impossible data low

omit five in
theorem high_four :
    finrank K (D a η) = 0 ∧ 8 ≤ finrank K (Z a η) ∧
    finrank K (planeValues a η) = 4 ∧ 18 ≤ finrank K (dualTest a η).range ∧
    finrank K (dualTest a η).range ≤ 20 := by
  obtain ⟨zero,large⟩ := high_zero hr n z
  obtain ⟨min,max,_⟩ := high_span hr n z
  have eq : finrank K (planeValues a η) = 4 := by
    by_contra bad
    exact exclude_five hr n z safe (by omega)
  exact ⟨zero,large,eq,four_lower hr n z eq,dual_upper n.nonzero hr⟩

end
end Rect33

#print axioms Rect33.exclude_five
#print axioms Rect33.high_four

