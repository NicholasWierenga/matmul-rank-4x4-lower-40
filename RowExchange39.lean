module

public import Exchange39

@[expose] public section

/-! Each row of the decoded matrix imposes at most two
constraints. The columns in that row kernel annihilate all
values of the row by the exchange identity. -/
namespace Length39.Exchange
open Matrix Module MMRank Projection44 High39
noncomputable section
variable {K : Type*} [Field K]
variable {H : Submodule K (V K)} {U : Submodule K (M4 K)} {B : M4 K →ₗ[K] M4 K}


def read (B : M4 K →ₗ[K] M4 K) (x : V K) : M4 K →ₗ[K] V K := (vecMulBilin K K x).comp B
abbrev values (U : Submodule K (M4 K)) (B : M4 K →ₗ[K] M4 K) (x : V K) :=
  U.map (read B x)
abbrev lost (U : Submodule K (M4 K)) (B : M4 K →ₗ[K] M4 K) (x : V K) :=
  U ⊓ (read B x).ker
abbrev space (H : Submodule K (V K)) (U : Submodule K (M4 K)) (B : M4 K →ₗ[K] M4 K)
    (x : V K) := H ⊓ coordinateOrthogonal (values U B x)

variable (A : Exchange H U B)
include A

theorem blocked (x : V K) {C : M4 K} (hC : C ∈ lost U B x) (p : V K) :
    C *ᵥ p ∈ space H U B x := by
  refine ⟨(columns_iff H C).mp (A.sub hC.1) p,?_⟩
  rintro _ ⟨E,hE,rfl⟩
  change (x ᵥ* B E) ⬝ᵥ (C *ᵥ p) = 0
  rw [dotProduct_mulVec,vecMul_vecMul,A.commute E hE C hC.1,← vecMul_vecMul,
    show x ᵥ* B C = 0 from hC.2,zero_vecMul,zero_dotProduct]

theorem two (x : V K) : finrank K (values U B x) ≤ 2 := by
  have hi : finrank K (values U B x) ≤ 4 :=
    (values U B x).finrank_le.trans_eq (by simp [V])
  have sub : lost U B x ≤ columnsIn (coordinateOrthogonal (values U B x)) :=
    fun C hC => (columns_iff _ _).mpr (fun p => (A.blocked x hC p).2)
  have bound := Submodule.finrank_mono sub
  rw [columns_dim,finrank_coordinateOrthogonal,Fintype.card_fin] at bound
  have card : finrank K (values U B x) + finrank K (lost U B x) = finrank K U :=
    count_kernel _ _
  have big := A.size
  exact (show ∀ r k d : ℕ, r ≤ 4 → k ≤ 4 * (4-r) → r+k=d → 9≤d → r≤2 by
    intros;omega) _ _ _ hi bound card big

theorem joint (x y : V K) :
    2 ≤ finrank K ↥(space H U B x ⊓ space H U B y : Submodule K (V K)) := by
  let W := lost U B x ⊓ (read B y).ker
  have sub : W ≤ columnsIn (space H U B x ⊓ space H U B y) := by
    intro C hC
    exact (columns_iff _ _).mpr (fun p => ⟨A.blocked x hC.1 p,A.blocked y ⟨hC.1.1,hC.2⟩ p⟩)
  have hi := Submodule.finrank_mono sub
  rw [columns_dim] at hi
  have card : finrank K (values U B x) + finrank K (lost U B x) = finrank K U :=
    count_kernel _ _
  have other : finrank K ((lost U B x).map (read B y)) + finrank K W = finrank K (lost U B x) :=
    count_kernel _ _
  have low := (Submodule.finrank_mono (Submodule.map_mono
    (show lost U B x ≤ U from inf_le_left) (f:=read B y))).trans (A.two y)
  have big := A.size
  have cap := A.two x
  omega

end
end Length39.Exchange
