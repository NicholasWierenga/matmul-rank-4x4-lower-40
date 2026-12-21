module

public import RowExchange39

@[expose] public section

/-! Two row tests leave at least five dimensions of input
matrices. Their columns span the same plane as those from
any single active row test. -/
namespace Length39.Exchange
open Matrix Module MMRank Projection44 High39
noncomputable section
variable {K : Type*} [Field K]
variable {H : Submodule K (V K)} {U : Submodule K (M4 K)} {B : M4 K →ₗ[K] M4 K}


variable (A : Exchange H U B)
include A

theorem restriction_small (W : Submodule K (M4 K)) (sub : W ≤ U)
    (vanish : ∀ C ∈ W, ∀ r : V K, ∀ p ∈ H, (r ᵥ* B C) ⬝ᵥ p = 0) :
    finrank K W ≤ 5 := by
  have inside : W.map B ≤ matricesInto (S:=Fin 4) (coordinateOrthogonal H) := by
    rintro _ ⟨C,hC,rfl⟩
    apply (mem_matricesInto _ _).mpr
    rintro _ ⟨r,rfl⟩ p hp
    exact (dotProduct_comm _ _).trans (vanish C hC r p hp)
  have low := (Submodule.finrank_mono (show W ⊓ B.ker ≤ U ⊓ B.ker from
    inf_le_inf_right _ sub)).trans A.kernel
  have hi := Submodule.finrank_mono inside
  rw [finrank_matricesInto,finrank_coordinateOrthogonal,A.dim,Fintype.card_fin] at hi
  have h := count_kernel B W
  omega

theorem proper : ∃ x : V K, finrank K (space H U B x) ≤ 2 := by
  by_contra! all
  have small : finrank K U ≤ 5 := by
    apply A.restriction_small U le_rfl
    intro C hC r p hp
    have eq := Submodule.eq_of_le_of_finrank_le
      (show space H U B r ≤ H from inf_le_left) (A.dim.le.trans (all r))
    exact (eq.ge hp).2 _ ⟨C,hC,rfl⟩
  have big := A.size
  omega

theorem spans {q : V K} (zero : ∀ C ∈ U, ∀ v, q ⬝ᵥ (C *ᵥ v) = 0) :
    H ≤ coordinateHyperplane q := by
  have sub : U ≤ columnsIn (H ⊓ coordinateHyperplane q) := by
    intro C hC
    exact (columns_iff _ _).mpr (fun v => ⟨(columns_iff _ _).mp (A.sub hC) v,zero C hC v⟩)
  have le := Submodule.finrank_mono sub
  rw [columns_dim] at le
  have big := A.size
  have eq := Submodule.eq_of_le_of_finrank_le
    (show H ⊓ coordinateHyperplane q ≤ H from inf_le_left) (by rw [A.dim];omega)
  exact eq.ge.trans inf_le_right

theorem impossible : False := by
  obtain ⟨x,hx⟩ := A.proper
  have sub (y : V K) : space H U B x ≤ space H U B y :=
    (Submodule.eq_of_le_of_finrank_le inf_le_left (hx.trans (A.joint x y))).ge.trans inf_le_right
  have small : finrank K (lost U B x) ≤ 5 := by
    apply A.restriction_small _ inf_le_left
    intro C hC r
    suffices H ≤ coordinateHyperplane (r ᵥ* B C) from fun p hp => this hp
    apply A.spans
    intro E hE v
    have e : (r ᵥ* B E) ⬝ᵥ (C *ᵥ v) = 0 := (sub r (A.blocked x hC v)).2 _ ⟨E,hE,rfl⟩
    rw [dotProduct_mulVec,vecMul_vecMul,A.commute C hC.1 E hE,← vecMul_vecMul,← dotProduct_mulVec]
    exact e
  have low := A.size
  have cap := A.two x
  have d : finrank K (values U B x) + finrank K (lost U B x) = finrank K U :=
    count_kernel _ _
  omega

end
end Length39.Exchange
#print axioms Length39.Exchange.impossible
