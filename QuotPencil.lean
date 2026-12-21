module

public import CommThree

@[expose] public section

/-! A commuting family on a quotient still has an evaluation
dropping two ranks. -/
namespace Five39
open Module
noncomputable section
variable {K U X : Type*} [Field K] [IsAlgClosed K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]

theorem quotient_pencil (B : U →ₗ[K] End K X) (D : Submodule K X)
    (stable : ∀ u, D ≤ D.comap (B u))
    (comm : ∀ u v x, B u (B v x) - B v (B u x) ∈ D)
    (ud : 3 ≤ finrank K U) (xd : finrank K X = 3) (small : finrank K D ≤ 1)
    (wide : ∀ u, u ≠ 0 → 2 ≤ finrank K (B u).range) : False := by
  let A : U →ₗ[K] End K (X ⧸ D) :=
    { toFun := fun u => D.mapQ D (B u) (stable u)
      map_add' := by
        intro u v
        apply LinearMap.ext
        intro x
        obtain ⟨y,rfl⟩ := D.mkQ_surjective x
        change D.mkQ (B (u+v) y) = D.mkQ (B u y) + D.mkQ (B v y)
        rw [map_add,LinearMap.add_apply,map_add]
      map_smul' := by
        intro t u
        apply LinearMap.ext
        intro x
        obtain ⟨y,rfl⟩ := D.mkQ_surjective x
        change D.mkQ (B (t • u) y) = t • D.mkQ (B u y)
        rw [map_smul,LinearMap.smul_apply,map_smul] }
  have commute (u v : U) (x : X ⧸ D) : A u (A v x) = A v (A u x) := by
    obtain ⟨y,rfl⟩ := D.mkQ_surjective x
    change D.mkQ (B u (B v y)) = D.mkQ (B v (B u y))
    rw [← sub_eq_zero,← map_sub]
    exact (Submodule.Quotient.mk_eq_zero D).mpr (comm u v y)
  have dx : finrank K (X ⧸ D) = finrank K X - finrank K D := Submodule.finrank_quotient D
  apply commuting_pencil A commute ud (by omega)
  intro u un
  let F := D.mkQ.domRestrict (B u).range
  have lo : F.ker.map (B u).range.subtype ≤ D := by
    rintro _ ⟨x,hx,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero D).mp (LinearMap.mem_ker.mp hx)
  have hi : F.range ≤ (A u).range := by
    rintro _ ⟨⟨_,⟨x,rfl⟩⟩,rfl⟩
    exact ⟨D.mkQ x,rfl⟩
  have h := Submodule.finrank_mono lo
  rw [Submodule.finrank_map_subtype_eq] at h
  have k := Submodule.finrank_mono hi
  have e := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=(B u).range) (V₂:=X ⧸ D) F
  have w := wide u un
  omega

end
end Five39
