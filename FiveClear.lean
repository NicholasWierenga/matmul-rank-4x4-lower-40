module

public import ConstantSeven

@[expose] public section

/-! With five column maps, a diagonal overlap would produce a
surjective rectangular pencil at every nonzero row. -/
namespace Length39.Projected
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39 High39.Tests
noncomputable section
variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable (D : Submodule K (X →ₗ[K] V K)) (J : X →ₗ[K] V K)


theorem clear [IsAlgClosed K] (five : finrank K D = 5) (dx : finrank K X = 3)
    (rank : ∀ u, u ≠ 0 → finrank K (Q D u).ker ≤ 1) (inj : Function.Injective J)
    (s : V K) (h : diag J s ∈ (pack D).range) : s = 0 := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=X →ₗ[K] V K) _
  obtain ⟨g,hg⟩ := h
  let R := unpack D g
  by_contra sn
  obtain ⟨b,bs⟩ := exists_dotProduct_eq_one _ sn
  have inc : J.range ≤ R.range := by
    rintro _ ⟨u,rfl⟩
    exact ⟨Q D u b,(pair_value D J hg u b).trans (by rw [bs,one_smul])⟩
  have upper : finrank K R.ker ≤ 2 := by
    have h := R.finrank_range_add_finrank_ker
    have l := Submodule.finrank_mono inc
    rw [LinearMap.finrank_range_of_inj inj,dx] at l
    rw [dual_size D five] at h
    omega
  let A := coordinateHyperplane s
  have da : finrank K A = 3 := Nat.add_right_cancel (hyper_dim _ sn)
  let E : X ≃ₗ[K] A := LinearEquiv.ofFinrankEq _ _ (dx.trans da.symm)
  let B : X →ₗ[K] X →ₗ[K] R.ker :=
    { toFun := fun u => ((Q D u).comp (A.subtype.comp E.toLinearMap)).codRestrict R.ker (by
        intro y
        change unpack D g (Q D u (E y).val) = 0
        rw [pair_value D J hg,dotProduct_comm,show s ⬝ᵥ (E y).val = 0 from (E y).property,zero_smul])
      map_add' := by
        intro v w
        apply LinearMap.ext
        intro y
        exact Subtype.ext (DFunLike.congr_fun (map_add (Q D) v w) (E y).val)
      map_smul' := by
        intro c v
        apply LinearMap.ext
        intro y
        exact Subtype.ext (DFunLike.congr_fun (map_smul (Q D) c v) (E y).val) }
  let _ : AddCommGroup R.ker := Submodule.addCommGroup (R:=K) (M:=Dual K D) _
  have low (u : X) (un : u ≠ 0) : 2 ≤ finrank K (B u).range := by
    let P := A.subtype.comp E.toLinearMap
    have pi : Function.Injective P := fun _ _ he => E.injective (Subtype.ext he)
    have le : (B u).ker.map P ≤ (Q D u).ker := by
      rintro _ ⟨y,hy,rfl⟩
      exact congrArg Subtype.val (LinearMap.mem_ker.mp hy)
    have z := (Submodule.finrank_mono le).trans (rank u un)
    rw [← (Submodule.equivMapOfInjective _ pi _).finrank_eq] at z
    have d := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=X) (V₂:=R.ker) (B u)
    omega
  let _ : Nontrivial X := finrank_pos_iff.mp (show 0 < finrank K X by omega)
  have onto (v : X) (vn : v ≠ 0) : Function.Surjective (B v) := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    exact le_antisymm (Submodule.finrank_le _) (upper.trans (low v vn))
  have bound := not_onto_small (K:=K) (X:=X) (W:=R.ker) B onto
  obtain ⟨v,vn⟩ := exists_ne (0 : X)
  have bad := (low v vn).trans ((Submodule.finrank_le _).trans bound)
  omega

end
end Length39.Projected
