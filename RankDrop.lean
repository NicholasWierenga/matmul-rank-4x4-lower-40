module

public import CodimensionPencil

@[expose] public section

/-! A three-dimensional family of linear maps from dimension
three to dimension at most four contains a noninjective map
for a nonzero parameter. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

section
variable {A X Y : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

omit [Fintype I] in
theorem rank_drop [IsAlgClosed K] (da : finrank K A = 3)
    (dx : finrank K X = 3) (dy : finrank K Y ≤ 4)
    (T : A →ₗ[K] X →ₗ[K] Y) :
    ∃ u : A, u ≠ 0 ∧ ∃ x : X, x ≠ 0 ∧ T u x = 0 := by
  by_contra! h
  have nz (u : A) (x : X) (e : T u x = 0) : u = 0 ∨ x = 0 := by
    by_cases un : u = 0
    · exact Or.inl un
    exact Or.inr (by_contra (fun xn => h u un x xn e))
  let _ : Nontrivial A := finrank_pos_iff.mp (show 0 < finrank K A by omega)
  obtain ⟨u,un⟩ := exists_ne (0 : A)
  have inj : Function.Injective (T u) :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (fun x e => (nz u x e).resolve_left un))
  have lo := LinearMap.finrank_le_finrank_of_injective inj
  by_cases small : finrank K Y = 3
  · have bad := finrank_right_le_one_of_nonsingular_bilinear (da.trans small.symm) T nz
    omega
  let E := (threeEquiv X dx).symm
  let B : A →ₗ[K] P3 K →ₗ[K] Y :=
    { toFun := fun a => (T a).comp E.toLinearMap
      map_add' := by intro a b;rw [map_add,LinearMap.add_comp]
      map_smul' := by intro c a;rw [map_smul,LinearMap.smul_comp];rfl }
  have bad := Pencil.bound (K:=K) (A:=A) (r:=3) (W:=Y) (by omega) B
    (fun a y e => (nz a (E y) e).imp_right (fun h => E.injective (h.trans (map_zero E).symm)))
  omega

end

end
end High39
