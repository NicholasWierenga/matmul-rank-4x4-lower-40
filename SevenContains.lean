module

public import AfterEqual

@[expose] public section

/-! Seven independent linear maps from a four-space to a three-space
include a rank-one combination. This uses only the codimension-one
pencil bound. -/
namespace High39
open Module Projection44 MMRank
noncomputable section
variable {K A Y F : Type*} [Field K] [IsAlgClosed K]
  [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
  [AddCommGroup F] [Module K F] [FiniteDimensional K F]

theorem bigger_drop (da : finrank K A = 3) (dy : finrank K Y = 4)
    (df : finrank K F ≤ 5) (B : A →ₗ[K] Y →ₗ[K] F) :
    ∃ h : A, h ≠ 0 ∧ ∃ x : Y, x ≠ 0 ∧ B h x = 0 := by
  by_contra! bad
  have nz (u : A) (x : Y) (e : B u x = 0) : u = 0 ∨ x = 0 := by
    by_cases un : u = 0
    · exact Or.inl un
    exact Or.inr (by_contra (fun xn => bad u un x xn e))
  let _ : Nontrivial A := finrank_pos_iff.mp (show 0 < finrank K A by omega)
  obtain ⟨u,un⟩ := exists_ne (0 : A)
  have inj : Function.Injective (B u) :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (fun x e => (nz u x e).resolve_left un))
  have lo := LinearMap.finrank_le_finrank_of_injective inj
  by_cases small : finrank K F = 4
  · let _ : Nontrivial Y := finrank_pos_iff.mp (show 0 < finrank K Y by omega)
    have h := finrank_right_le_one_of_nonsingular_bilinear (dy.trans small.symm) B.flip
      (fun x u e => (nz u x e).symm)
    omega
  let E : V K ≃ₗ[K] Y := LinearEquiv.ofFinrankEq _ _ (by rw [dy];simp [V])
  let T : A →ₗ[K] V K →ₗ[K] F :=
    { toFun := fun a => (B a).comp E.toLinearMap
      map_add' := by intro a b;rw [map_add,LinearMap.add_comp]
      map_smul' := by intro c a;rw [map_smul,LinearMap.smul_comp];rfl }
  have h := Pencil.bound (K:=K) (A:=A) (r:=4) (W:=F) (by omega) T
    (fun a y e => (nz a (E y) e).imp_right (fun h => E.injective (h.trans (map_zero E).symm)))
  omega

def pure (K Y F : Type*) [Field K] [AddCommGroup Y] [Module K Y]
    [AddCommGroup F] [Module K F] : F →ₗ[K] Dual K Y →ₗ[K] Y →ₗ[K] F where
  toFun h :=
    { toFun := fun ℓ => ℓ.smulRight h
      map_add' := by intro f g;apply LinearMap.ext;intro x;exact add_smul (f x) (g x) h
      map_smul' := by intro c f;apply LinearMap.ext;intro x;exact mul_smul c (f x) h }
  map_add' := by
    intro h g
    apply LinearMap.ext
    intro ℓ
    apply LinearMap.ext
    intro x
    exact smul_add (ℓ x) h g
  map_smul' := by
    intro c h
    apply LinearMap.ext
    intro ℓ
    apply LinearMap.ext
    intro x
    exact smul_comm (ℓ x) c h

omit [FiniteDimensional K Y] [FiniteDimensional K F] [IsAlgClosed K] in
theorem pure_inj {h : F} (hn : h ≠ 0) : Function.Injective (pure K Y F h) := by
  intro ℓ k e
  apply LinearMap.ext
  intro x
  exact smul_left_injective K hn (DFunLike.congr_fun e x)

theorem seven_contains (dy : finrank K Y = 4) (df : finrank K F = 3)
    (H : Submodule K (Y →ₗ[K] F)) (high : 7 ≤ finrank K H) :
    ∃ h : F, h ≠ 0 ∧ ∃ ℓ : Dual K Y, ℓ ≠ 0 ∧ pure K Y F h ℓ ∈ H := by
  let T := (H.mkQ.compRight K).comp (pure K Y F)
  have cap : finrank K ((Y →ₗ[K] F) ⧸ H) ≤ 5 := by
    rw [Submodule.finrank_quotient,Module.finrank_linearMap,dy,df]
    omega
  obtain ⟨h,hn,ℓ,ln,e⟩ := bigger_drop df (by simpa using dy : finrank K (Dual K Y) = 4) cap T
  exact ⟨h,hn,ℓ,ln,(Submodule.Quotient.mk_eq_zero H).mp e⟩

end
end High39
