module

public import Representation39

@[expose] public section

/-! A bilinear map from dimensions three and four to a
space of dimension at most three loses two dimensions somewhere. -/
namespace Length39.Section
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last DefectRatio
variable {v : V K} {D : Submodule K (Maps K)}


omit [Fintype I] in
theorem drop_two [IsAlgClosed K]
    {H X Z : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
    (F : H →ₗ[K] X →ₗ[K] Z)
    (dh : finrank K H = 3) (dx : finrank K X = 4) (dz : finrank K Z ≤ 3) :
    ∃ h : H, h ≠ 0 ∧ 2 ≤ finrank K (F h).ker := by
  by_contra! small
  have high (h : H) (hn : h ≠ 0) : 3 ≤ finrank K (F h).range := by
    have k := small h hn
    have d := (F h).finrank_range_add_finrank_ker
    omega
  let _ : Nontrivial H := Module.nontrivial_of_finrank_pos (show 0 < finrank K H by omega)
  obtain ⟨u,hu⟩ := exists_ne (0 : H)
  have size : finrank K Z = 3 := le_antisymm dz ((high u hu).trans (F u).range.finrank_le)
  let T : H →ₗ[K] Dual K Z →ₗ[K] Dual K X :=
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
  obtain ⟨w,wn,φ,pn,zero⟩ := rank_drop (K:=K) (A:=H) (X:=Dual K Z) (Y:=Dual K X)
    dh (by rw [Subspace.dual_finrank_eq,size]) (by rw [Subspace.dual_finrank_eq,dx]) T
  have eq : (F w).range = ⊤ := Submodule.eq_top_of_finrank_eq
    (le_antisymm (F w).range.finrank_le (dz.trans (high w wn)))
  apply pn
  apply LinearMap.ext
  intro z
  obtain ⟨b,rfl⟩ := LinearMap.range_eq_top.mp eq z
  exact DFunLike.congr_fun zero b

omit [Fintype I] in
theorem singular_in [IsAlgClosed K] (L : Submodule K D) (dim : 2 ≤ finrank K L) :
    ∃ d ∈ L, d ≠ (0 : D) ∧ ∃ u : V K, u ≠ 0 ∧ d.val u = 0 := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  let _ : AddCommGroup L := Submodule.addCommGroup (R:=K) (M:=D) _
  let Q := D.subtype.comp L.subtype
  by_contra! none
  have nz (u : V K) (d : L) (e : Q.flip u d = 0) : u = 0 ∨ d = 0 := by
    by_cases un : u = 0
    · exact Or.inl un
    exact Or.inr (by_contra (fun dn => none _ d.property (fun h => dn (Subtype.ext h)) _ un e))
  have hi := finrank_right_le_one_of_nonsingular_bilinear
    (K:=K) (T:=V K) (U:=L) (V:=V K) rfl Q.flip nz
  exact (by decide : ¬(2:ℕ) ≤ 1) (dim.trans hi)

end
end Length39.Section
