module

public import LiveTests

@[expose] public section

/-! A 25-dimensional dual budget enforces a rank-four physical
bound both before and after projection. -/
namespace High39.Tests
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable (D : Submodule K (X →ₗ[K] V K)) (J : X →ₗ[K] V K)

variable [IsAlgClosed K]

theorem no_five (five : finrank K D = 5) (inj : Function.Injective J)
    (A : P3 K →ₗ[K] X) (ai : Function.Injective A)
    (W : Submodule K (Space K X)) (sub : both D J ≤ W) (cap : finrank K W ≤ 25)
    (large : ∀ u : P3 K, u ≠ 0 → ∀ b : V K, b ≠ 0 →
      3 ≤ finrank K (W.map (atPair (A u) b)))
    (p : X) (np : J p ≠ 0)
    (full : ∀ b : V K, b ≠ 0 → finrank K (W.map (atPair p b)) = 4) :
    False := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=X →ₗ[K] V K) _
  have dim : finrank K (P3 K) = 3 := by simp [P3]
  have big : 3 ≤ finrank K X := dim.ge.trans (LinearMap.finrank_le_finrank_of_injective ai)
  have size := no_block D J five big inj p np W sub cap full
  obtain ⟨u,un,b,bn,z⟩ := bigger_drop (K:=K) (A:=P3 K) (Y:=V K) (F:=Dual K D)
    dim (by simp [V]) (dual_size D five).le ((Q D).comp A)
  have non : J (A u) ≠ 0 :=
    fun h => un (ai (inj (h.trans (by rw [map_zero,map_zero]))))
  have bound := blocked_bound D J W sub cap non (show Q D (A u) b = 0 from z)
  have low := large _ un _ bn
  omega

theorem four_bound (inj : Function.Injective J)
    (A : P3 K →ₗ[K] X) (ai : Function.Injective A)
    (W : Submodule K (Space K X)) (sub : ∀ E ≤ D, both E J ≤ W) (cap : finrank K W ≤ 25)
    (large : ∀ u : P3 K, u ≠ 0 → ∀ b : V K, b ≠ 0 →
      3 ≤ finrank K (W.map (atPair (A u) b)))
    (p : X) (np : J p ≠ 0)
    (full : ∀ b : V K, b ≠ 0 → finrank K (W.map (atPair p b)) = 4) :
    finrank K D ≤ 4 := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=X →ₗ[K] V K) _
  by_contra! many
  let B := Module.finBasis K D
  let z := B ∘ Fin.castLE (show 5 ≤ finrank K D from many)
  have li : LinearIndependent K z := B.linearIndependent.comp _ (Fin.castLE_injective _)
  let P := Submodule.span K (Set.range z)
  let E := P.map D.subtype
  have le : E ≤ D := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have five : finrank K E = 5 := by
    unfold E P
    rw [Submodule.finrank_map_subtype_eq,finrank_span_eq_card li,Fintype.card_fin]
  exact no_five E J five inj A ai W (sub E le) cap large p np full

end
end High39.Tests
#print axioms High39.Tests.no_five
#print axioms High39.Tests.four_bound
