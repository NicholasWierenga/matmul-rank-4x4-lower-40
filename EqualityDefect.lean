module

public import TripleSize

@[expose] public section

/-! Equality in the three-center count confines every value of
the whole defect map to the image at a single row. -/
namespace Moving39
open Module MMRank Projection44
noncomputable section
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y]
variable (Q : X →ₗ[K] V K →ₗ[K] Y)


theorem triple_equality [Infinite K] (S : Set (V K)) (line : OpenLine K S)
    (P : Submodule K (V K)) (dp : finrank K P = 3)
    (live : (S ∩ (P : Set (V K))).Nonempty) (n : ℕ)
    (size : ∀ f ∈ S ∩ (P : Set (V K)), finrank K (fibre Q f) = n)
    (eq : 3*n = finrank K X + 2*finrank K Q.ker) :
    ∃ u, finrank K (Q.flip u).range + finrank K Q.ker ≤ n ∧
      ∀ v : V K, (Q.flip v).range ≤ (Q.flip u).range := by
  obtain ⟨u,⟨h,⟨_,hp⟩,hn⟩,bound⟩ :=
    triple_row Q _ n size (covers_slice S line P dp live)
  refine ⟨u,by omega,?_⟩
  let L := coordinateHyperplane u
  have out : ¬ P ≤ L := fun le => hn ((dotProduct_comm h u).trans (le hp))
  let T := (S ∩ (P : Set (V K))) ∩ {f | f ∉ L}
  have wide : coversThree T := slices_avoid S line P dp live L out
  intro v
  let H := (Q.flip u).range.comap (Q.flip v)
  have sub (f : V K) (hf : f ∈ T) : fibre Q f ≤ H := by
    have nn : f ⬝ᵥ u ≠ 0 := fun hz => hf.2 ((dotProduct_comm u f).trans hz)
    intro x hx
    change Q x v ∈ (Q.flip u).range
    rw [fibre_value Q f x hx u nn v]
    exact Submodule.smul_mem _ _ (show Q x u ∈ (Q.flip u).range from ⟨_,rfl⟩)
  have lower := triple_lower Q T n (fun f hf => size _ hf.1) wide H sub
  have top : H = ⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm H.finrank_le (by omega))
  rintro _ ⟨x,rfl⟩
  exact (show x ∈ H by rw [top];trivial)

end
end Moving39
