module

public import StarProjection

@[expose] public section

/-! Specialization of a constraint along a linear matrix pencil.
Two kernel dimensions have a fixed lower bound on their sum,
which is sharp at the target. The argument works in any
characteristic and needs only finitely many exceptional scalars. -/
namespace Square39
open Module
noncomputable section
variable {K X Y U V T : Type*} [Field K] [Infinite K]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup V] [Module K V] [AddCommGroup T] [Module K T]

theorem specialize_kernel (A B : X →ₗ[K] Y) (D E : U →ₗ[K] V)
    (P Q : X →ₗ[K] T) (S : Set K) (hs : S.Finite)
    (bound : ∀ t ∉ S, finrank K A.ker + finrank K D.ker ≤
      finrank K (B - t • A).ker + finrank K (E - t • D).ker)
    (extra : ∀ t ∉ S, (B - t • A).ker ≤ (Q - t • P).ker) :
    A.ker ≤ P.ker := by
  obtain ⟨t,ht⟩ := (hs.union ((Rank38.finite_drop (A.prod P) (B.prod Q)).union
    (Rank38.finite_drop D E))).exists_notMem
  have out : t ∉ S := fun h => ht (Or.inl h)
  have r1 : finrank K (A.prod P).range ≤ finrank K ((B.prod Q) - t • (A.prod P)).range :=
    le_of_not_gt (fun h => ht (Or.inr (Or.inl h)))
  have r2 : finrank K D.range ≤ finrank K (E - t • D).range :=
    le_of_not_gt (fun h => ht (Or.inr (Or.inr h)))
  have eq : (B.prod Q) - t • (A.prod P) = (B - t • A).prod (Q - t • P) := by
    apply LinearMap.ext
    intro x
    rfl
  have h := ((B.prod Q) - t • (A.prod P)).finrank_range_add_finrank_ker
  have hk := (A.prod P).finrank_range_add_finrank_ker
  rw [eq,LinearMap.ker_prod,inf_eq_left.mpr (extra t out)] at h
  rw [eq] at r1
  rw [LinearMap.ker_prod] at hk
  have g := D.finrank_range_add_finrank_ker
  have g' := (E-t • D).finrank_range_add_finrank_ker
  have sum := bound t out
  have incl : A.ker ⊓ P.ker ≤ A.ker := inf_le_left
  exact inf_eq_left.mp (Submodule.eq_of_le_of_finrank_le incl (by omega))

end
end Square39
