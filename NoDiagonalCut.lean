module

public import AfterEqual

@[expose] public section

/-! A full response of dimension five and rank at least three
everywhere cannot map onto a diagonal test even on a hyperplane
of the parameters. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

omit [Fintype I] in
theorem no_diagonal_cut [IsAlgClosed K] {Y : Type*}
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y] (dy : finrank K Y = 5)
    (Q : V K →ₗ[K] V K →ₗ[K] Y) (cap : ∀ v, v ≠ 0 → finrank K (Q v).ker ≤ 1)
    (R : Y →ₗ[K] V K) (H : Submodule K (V K)) (dh : finrank K H = 3)
    (s : V K) (e : ∀ v ∈ H, ∀ x, R (Q v x) = (s ⬝ᵥ x) • v) : s = 0 := by
  by_contra sn
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ sn
  have inc : H ≤ R.range := by
    intro v hv
    exact ⟨_,(e v hv x).trans (by rw [dotProduct_comm,hx,one_smul])⟩
  have upper : finrank K R.ker ≤ 2 := by
    have h := R.finrank_range_add_finrank_ker
    have l := Submodule.finrank_mono inc
    omega
  let A := coordinateHyperplane s
  have da : finrank K A = 3 := Nat.add_right_cancel (hyper_dim _ sn)
  let E : H ≃ₗ[K] A := LinearEquiv.ofFinrankEq _ _ (dh.trans da.symm)
  let B : H →ₗ[K] H →ₗ[K] R.ker :=
    { toFun := fun v => ((Q v.val).comp (A.subtype.comp E.toLinearMap)).codRestrict R.ker (by
        intro y
        change R (Q v.val (E y).val) = 0
        rw [e _ v.property,show s ⬝ᵥ (E y).val = 0 from (E y).property,zero_smul])
      map_add' := by
        intro v w
        apply LinearMap.ext
        intro y
        exact Subtype.ext (DFunLike.congr_fun (map_add Q v.val w.val) (E y).val)
      map_smul' := by
        intro c v
        apply LinearMap.ext
        intro y
        exact Subtype.ext (DFunLike.congr_fun (map_smul Q c v.val) (E y).val) }
  have low (v : H) (vn : v ≠ 0) : 2 ≤ finrank K (B v).range := by
    let J := A.subtype.comp E.toLinearMap
    have inj : Function.Injective J := fun _ _ he => E.injective (Subtype.ext he)
    have le : (B v).ker.map J ≤ (Q v.val).ker := by
      rintro _ ⟨y,hy,rfl⟩
      exact congrArg Subtype.val (LinearMap.mem_ker.mp hy)
    have z := (Submodule.finrank_mono le).trans (cap _ (fun h => vn (Subtype.ext h)))
    rw [← (Submodule.equivMapOfInjective _ inj _).finrank_eq] at z
    have d := (B v).finrank_range_add_finrank_ker
    omega
  let _ : Nontrivial H := finrank_pos_iff.mp (show 0 < finrank K H by omega)
  have onto (v : H) (vn : v ≠ 0) : Function.Surjective (B v) :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le _) (upper.trans (low v vn))))
  have bound := not_onto_small (K:=K) (X:=H) (W:=R.ker) B onto
  obtain ⟨v,vn⟩ := exists_ne (0 : H)
  have bad := (low v vn).trans ((Submodule.finrank_le _).trans bound)
  omega

end
end High39
