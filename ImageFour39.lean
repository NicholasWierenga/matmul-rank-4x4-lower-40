module

public import ReadClass39

@[expose] public section

/-! If a three-dimensional parameter subspace gave only three
response values, the dual rectangular pencil would drop rank. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}


omit [Fintype I] in
theorem image_four [IsAlgClosed K] {Y : Type*} [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    (Q : V K →ₗ[K] V K →ₗ[K] Y)
    (cap : ∀ u, u ≠ 0 → finrank K (Q u).ker ≤ 1)
    (H : Submodule K (V K)) (dh : finrank K H = 3) (Z : Submodule K Y)
    (sub : ∀ u ∈ H, (Q u).range ≤ Z) : 4 ≤ finrank K Z := by
  by_contra! small
  have high (u : H) (un : u ≠ 0) : 3 ≤ finrank K (Q u.val).range := by
    have k := cap u.val (fun h => un (Subtype.ext h))
    have d := (Q u.val).finrank_range_add_finrank_ker
    rw [show finrank K (V K) = 4 by simp [V]] at d
    omega
  let _ : Nontrivial H := Module.nontrivial_of_finrank_pos (show 0 < finrank K H by omega)
  obtain ⟨u,hu⟩ := exists_ne (0 : H)
  have dz : finrank K Z = 3 := le_antisymm (Nat.le_of_lt_succ small)
    ((high u hu).trans (Submodule.finrank_mono (sub _ u.property)))
  let F : H →ₗ[K] V K →ₗ[K] Z :=
    { toFun := fun w => (Q w.val).codRestrict Z (fun _ => sub _ w.property ⟨_,rfl⟩)
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro b
        exact Subtype.ext (DFunLike.congr_fun (map_add Q x.val y.val) b)
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro b
        exact Subtype.ext (DFunLike.congr_fun (map_smul Q c x.val) b) }
  let T : H →ₗ[K] Dual K Z →ₗ[K] Dual K (V K) :=
    { toFun := fun w => (F w).dualMap
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro φ
        apply LinearMap.ext
        intro b
        change φ (F (x+y) b) = φ (F x b) + φ (F y b)
        rw [map_add,LinearMap.add_apply,map_add]
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro φ
        apply LinearMap.ext
        intro b
        change φ (F (c • x) b) = c • φ (F x b)
        rw [map_smul,LinearMap.smul_apply,map_smul] }
  obtain ⟨w,wn,φ,pn,zero⟩ := rank_drop (K:=K) (A:=H) (X:=Dual K Z) (Y:=Dual K (V K))
    dh (by rw [Subspace.dual_finrank_eq,dz]) (by rw [Subspace.dual_finrank_eq];simp [V]) T
  have eq := Submodule.eq_of_le_of_finrank_le (sub _ w.property) (dz.le.trans (high w wn))
  apply pn
  apply LinearMap.ext
  intro z
  obtain ⟨b,hb⟩ := eq.ge z.property
  have ez : F w b = z := Subtype.ext hb
  rw [← ez]
  exact DFunLike.congr_fun zero b

end
end Length39
