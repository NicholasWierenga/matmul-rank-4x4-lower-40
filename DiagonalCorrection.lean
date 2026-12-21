module

public import TwoLeft

@[expose] public section

/-! A scalar extra test cannot coincide with a reading plus
a nonzero diagonal on a regular chart. -/
namespace High39.Transfer
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K : Type*} [Field K]

theorem no_diagonal [IsAlgClosed K] {Y : Type*}
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y] (dy : finrank K Y = 4)
    (Q : V K →ₗ[K] V K →ₗ[K] Y) (H : Submodule K (V K)) (dh : finrank K H = 3)
    (cap : ∀ v ∈ H, v ≠ 0 → finrank K (Q v).ker ≤ 1)
    (R₀ : Y →ₗ[K] V K) (g : V K) (gn : g ≠ 0) (s : V K)
    (e : ∀ v ∈ H, ∀ x, R₀ (Q v x) + (s ⬝ᵥ x) • v ∈ Submodule.span K {g}) : s = 0 := by
  by_contra sn
  let P := Submodule.span K {g}
  let R := -(P.mkQ.comp R₀)
  have ev (v : V K) (hv : v ∈ H) (x : V K) : R (Q v x) = (s ⬝ᵥ x) • P.mkQ v := by
    have h : P.mkQ (R₀ (Q v x) + (s ⬝ᵥ x) • v) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (e v hv x)
    rw [map_add,map_smul] at h
    exact (eq_neg_of_add_eq_zero_right h).symm
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ sn
  have inc : H.map P.mkQ ≤ R.range := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨_,(ev v hv x).trans (by rw [dotProduct_comm,hx,one_smul])⟩
  have upper : finrank K R.ker ≤ 2 := by
    have h := R.finrank_range_add_finrank_ker
    have l := Submodule.finrank_mono inc
    have k := count_kernel P.mkQ H
    have hi := Submodule.finrank_mono (show H ⊓ P.mkQ.ker ≤ P.mkQ.ker from inf_le_right)
    rw [Submodule.ker_mkQ,show finrank K P = 1 from finrank_span_singleton gn] at hi
    rw [Submodule.ker_mkQ] at k
    omega
  let A := coordinateHyperplane s
  have da : finrank K A = 3 := Nat.add_right_cancel (hyper_dim _ sn)
  let E : H ≃ₗ[K] A := LinearEquiv.ofFinrankEq _ _ (dh.trans da.symm)
  let B : H →ₗ[K] H →ₗ[K] R.ker :=
    { toFun := fun v => ((Q v.val).comp (A.subtype.comp E.toLinearMap)).codRestrict R.ker (by
        intro y
        change R (Q v.val (E y).val) = 0
        rw [ev _ v.property,show s ⬝ᵥ (E y).val = 0 from (E y).property,zero_smul])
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
    have z := (Submodule.finrank_mono le).trans (cap _ v.property (fun h => vn (Subtype.ext h)))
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
end High39.Transfer
