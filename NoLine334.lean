module

public import Cases334
public import MMRank.JointSymmetrizerNZDimension

@[expose] public section

/-! With at least three second-conductor dimensions and at least five
first-product dimensions, no fixed nonzero row can be blocked. The
quotient by such a row would have at most one symmetrizer. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]

section
variable {A T : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  [AddCommGroup T] [Module K T] [FiniteDimensional K T]

theorem nonsingular_target (d : 3 ≤ finrank K A) (B : A →ₗ[K] P K →ₗ[K] T)
    (nz : ∀ z u, B z u = 0 → z = 0 ∨ u = 0) : 5 ≤ finrank K T := by
  let _ : Nontrivial A := finrank_pos_iff.mp (by omega : 0 < finrank K A)
  obtain ⟨z,zn⟩ := exists_ne (0 : A)
  have inj : Function.Injective (B z) := by
    intro x y h
    exact sub_eq_zero.mp ((nz z (x-y) (by rw [map_sub,h,sub_self])).resolve_left zn)
  have low := LinearMap.finrank_le_finrank_of_injective inj
  have dp : finrank K (P K) = 3 := by simp [P]
  by_contra! h
  by_cases e : finrank K T = 3
  · have q := finrank_right_le_one_of_nonsingular_bilinear (dp.trans e.symm)
      B.flip (fun u z h => (nz z u h).symm)
    omega
  have e4 : finrank K T = 3+1 := by omega
  have q := Pencil.bound (r := 3) (K := K) (A := A) (W := T) e4 B nz
  omega

theorem nonsingular_spread (d : 3 ≤ finrank K A) (B : A →ₗ[K] P K →ₗ[K] T)
    (nz : ∀ z u, B z u = 0 → z = 0 ∨ u = 0) :
    5 ≤ finrank K ↥(⨆ z, (B z).range : Submodule K T) := by
  let V : Submodule K T := ⨆ z, (B z).range
  let G : A →ₗ[K] P K →ₗ[K] V :=
    { toFun z := (B z).codRestrict V (fun x => le_iSup (fun w => (B w).range) z ⟨x,rfl⟩)
      map_add' := by
        intro z w
        apply LinearMap.ext
        intro u
        apply Subtype.ext
        exact DFunLike.congr_fun (map_add B z w) u
      map_smul' := by
        intro c z
        apply LinearMap.ext
        intro u
        apply Subtype.ext
        exact DFunLike.congr_fun (map_smul B c z) u }
  exact nonsingular_target d G (fun z u h => nz z u (congrArg Subtype.val h))

end

section
variable {A F : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  [AddCommGroup F] [Module K F] [FiniteDimensional K F]
  (B : A →ₗ[K] P K →ₗ[K] S K →ₗ[K] F)
  (nz : ∀ z u, B z u = 0 → z = 0 ∨ u = 0)
  (da : 3 ≤ finrank K A) (df : finrank K F = 2)

include nz da df in
theorem common_cap (L : Submodule K (S K)) (dl : finrank K L = 1)
    (kill : ∀ z u, L ≤ (B z u).ker) : finrank K (jointSymmetrizer B) ≤ 4 := by
  let e := LinearEquiv.ofFinrankEq (S K ⧸ L) (P K) (R := K) (by
    rw [Submodule.finrank_quotient,dl];simp [S,P])
  let q := e.toLinearMap.comp L.mkQ
  have sur : Function.Surjective q := e.surjective.comp L.mkQ_surjective
  obtain ⟨r,hr⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  have zero (x : S K) : q x = 0 → x ∈ L := by
    intro h
    exact (Submodule.Quotient.mk_eq_zero L).mp (e.injective (h.trans (map_zero e).symm))
  let R : A →ₗ[K] P K →ₗ[K] P K →ₗ[K] F :=
    { toFun z :=
        { toFun u := (B z u).comp r
          map_add' := by intros; rw [map_add,LinearMap.add_comp]
          map_smul' := by intros; rw [map_smul,LinearMap.smul_comp]; rfl }
      map_add' := by intros; apply LinearMap.ext; intro; rw [map_add]; rfl
      map_smul' := by intros; apply LinearMap.ext; intro; rw [map_smul]; rfl }
  have fact (z : A) (u : P K) (x : S K) : R z u (q x) = B z u x := by
    change B z u (r (q x)) = _
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply kill z u
    apply zero
    rw [map_sub]
    exact sub_eq_zero.mpr (LinearMap.congr_fun hr (q x))
  have rn : ∀ z u, R z u = 0 → z = 0 ∨ u = 0 := by
    intro z u h
    apply nz z u
    apply LinearMap.ext
    intro x
    rw [← fact,h];rfl
  let _ : AddCommGroup (P K →ₗ[K] F) := inferInstance
  have spread := nonsingular_spread da R rn
  have cap := finrank_jointSymmetrizer_le_one_of_nz_capacity R rfl (by decide) rn
    (by rw [Fintype.card_fin,df];omega) (by rw [Fintype.card_fin,df];exact spread)
  let H := jointSymmetrizer B
  let _ : AddCommGroup H := Submodule.addCommGroup (R := K) (M := P K →ₗ[K] S K) H
  let G : H →ₗ[K] P K →ₗ[K] P K := (q.compRight K).comp H.subtype
  have sub : G.range ≤ jointSymmetrizer R := by
    rintro _ ⟨C,rfl⟩ z u v
    change R z u (q (C.val v)) = R z v (q (C.val u))
    rw [fact,fact,C.property z u v]
  have kd : finrank K G.ker ≤ 3 := by
    have hrange : ∀ C ∈ G.ker.map H.subtype, C.range ≤ L := by
      rintro _ ⟨C,hC,rfl⟩ _ ⟨u,rfl⟩
      exact zero _ (DFunLike.congr_fun (LinearMap.mem_ker.mp hC) u)
    have h := range_in_line_dim hrange
    rwa [Submodule.finrank_map_subtype_eq,show finrank K (P K) = 3 by simp [P],dl] at h
  have h := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥H) (V₂ := P K →ₗ[K] P K) G
  have hi := (Submodule.finrank_mono sub).trans cap
  change finrank K H ≤ 4
  omega

end
end
end Rank334

#print axioms Rank334.common_cap
