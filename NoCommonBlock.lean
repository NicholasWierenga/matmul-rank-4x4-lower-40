module

public import FourReadings

@[expose] public section

/-! A family with rank at least three on every nonzero row
and at most four independent column maps has no common blocker. -/
namespace High39.Tests
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable (D : Submodule K (X →ₗ[K] V K)) (J : X →ₗ[K] V K)

theorem no_common [IsAlgClosed K] (dx : finrank K X = 3) (small : finrank K D ≤ 4)
    (high : ∀ u : X, u ≠ 0 → finrank K (Q D u).ker ≤ 1)
    (b : V K) (bn : b ≠ 0) (all : ∀ u : X, b ∈ (Q D u).ker) : False := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=X →ₗ[K] V K) _
  obtain ⟨s,ss⟩ := exists_dotProduct_eq_one _ bn
  have sn : s ≠ 0 := by
    intro e
    rw [e,zero_dotProduct] at ss
    exact zero_ne_one ss
  let P := coordinateHyperplane s
  have dp : finrank K P = 3 := Nat.add_right_cancel (hyper_dim _ sn)
  let T : X →ₗ[K] P →ₗ[K] Dual K D :=
    { toFun := fun u => (Q D u).domRestrict P
      map_add' := by intros;rw [map_add];rfl
      map_smul' := by intros;rw [map_smul];rfl }
  have dd : finrank K (Dual K D) ≤ 4 := by
    unfold Dual
    rw [Module.finrank_linearMap,finrank_self,mul_one]
    exact small
  obtain ⟨u,un,x,xn,hx⟩ := rank_drop (K:=K) (A:=X) (X:=P) (Y:=Dual K D) dx dp dd T
  have sub : Submodule.span K {b} ≤ (Q D u).ker :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (all u)
  have eq := Submodule.eq_of_le_of_finrank_le sub ((high u un).trans_eq (finrank_span_singleton bn).symm)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (eq.ge (show x.val ∈ (Q D u).ker from hx))
  have zero : s ⬝ᵥ x.val = 0 := x.property
  rw [← hc,dotProduct_smul,ss,smul_eq_mul,mul_one] at zero
  exact xn (Subtype.ext (hc.symm.trans (by rw [zero,zero_smul];rfl)))

end
end High39.Tests
