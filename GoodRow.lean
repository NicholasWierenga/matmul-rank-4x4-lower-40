module

public import NoFixed
public import WideLabel

@[expose] public section

/-! At least one row has a blocked space of dimension at most one.
Otherwise a wide middle coefficient would be blocked on a plane. -/
namespace Rank38
open MMRank Matrix Module Projection44 Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K) (J : Chart K) (R : Test K)

omit [Fintype I] in
theorem six_full {X Y : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    (T : X →ₗ[K] Y) (W : Submodule K Y) (n : ℕ)
    (hx : finrank K X = 6) (hw : finrank K W ≤ (4-n)*3) (h : 2 ≤ n)
    (nz : ∀ x, T x = 0 → x = 0) (sub : T.range ≤ W) : T.range = W ∧ n = 2 := by
  have inj := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr nz)
  have r := LinearMap.finrank_range_of_inj inj
  have l := Submodule.finrank_mono sub
  exact ⟨Submodule.eq_of_le_of_finrank_le sub (by omega),by omega⟩

omit [Fintype I] in
theorem six_impossible {X Y P : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    [AddCommGroup P] [Module K P] [FiniteDimensional K P] [IsAlgClosed K]
    (T : P →ₗ[K] X →ₗ[K] Y) (hx : finrank K X = 6) (hy : finrank K Y ≤ 6)
    (hp : 2 ≤ finrank K P) (nz : ∀ z u, T u z = 0 → z = 0 ∨ u = 0) : False := by
  let _ : Nontrivial X := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank K X)
  let _ : Nontrivial P := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank K P)
  obtain ⟨u,hu⟩ := exists_ne (0 : P)
  have inj : Function.Injective (T u) := LinearMap.ker_eq_bot.mp
    (LinearMap.ker_eq_bot'.mpr (fun z h => (nz z u h).resolve_right hu))
  have le := LinearMap.finrank_le_finrank_of_injective inj
  have eq : finrank K X = finrank K Y := by omega
  have one := finrank_right_le_one_of_nonsingular_bilinear eq T.flip nz
  omega

theorem full_at (fr : Frame a η J R) (hz : finrank K (Z3 a η J) = 6)
    (u : P3 K) (hu : u ≠ 0) (h : 2 ≤ finrank K (blocked (family a η J) u)) :
    ((family a η J).flip u).range = smallRows η (blocked (family a η J) u) ∧
      finrank K (blocked (family a η J) u) = 2 := by
  let L := blocked (family a η J) u
  have nz := family_nz a η J fr.hη (rows_inj J R fr.hR) fr.h1 fr.hnz
  have sub : ((family a η J).flip u).range ≤ smallRows η L := by
    rintro _ ⟨z,rfl⟩
    rw [smallRows,Submodule.mem_iInf]
    intro v
    exact mem_blocked.mp v.property z
  exact six_full (K := K) (X := ↥(Z3 a η J)) (Y := V K →ₗ[K] coordinateHyperplane η)
    _ _ _ hz (smallRows_dim η fr.hη L) h (fun z he => (nz z u he).resolve_right hu) sub

theorem wide_fixed (fr : Frame a η J R) (hz : finrank K (Z3 a η J) = 6)
    (u : P3 K) (hu : u ≠ 0) (h : 2 ≤ finrank K (blocked (family a η J) u))
    (i : I) (hi : word a η J u i = 0) :
    (a.V i).vecMulLinear.range ≤ blocked (family a η J) u := by
  obtain ⟨full,dim⟩ := full_at a η J R fr hz u hu h
  apply (mem_matricesInto _ _).mp
  apply missing_rows a η fr.hη fr.hreg _ dim.le i
  rintro ⟨_,⟨T,hT,rfl⟩,hn⟩
  rw [← full] at hT
  obtain ⟨z,rfl⟩ := hT
  have ex : (coordinateHyperplane η).subtype.comp (family a η J z u) =
      rowLinearEquiv (second a η J z u) := by rw [rowLinearEquiv_apply]; rfl
  apply hn
  change a.toCoefficients.beta (rowLinearEquiv.symm
    ((coordinateHyperplane η).subtype.comp (family a η J z u))) i = 0
  rw [ex,LinearEquiv.symm_apply_apply,beta_second,Pi.mul_apply,hi,zero_mul]

theorem good_row [IsAlgClosed K] (fr : Frame a η J R) (hz : finrank K (Z3 a η J) = 6)
    (hr : Fintype.card I = 37) :
    ∃ u : P3 K, u ≠ 0 ∧ finrank K (blocked (family a η J) u) ≤ 1 := by
  by_contra! bad
  have ex : ∃ i, 2 ≤ (a.V i).rank := by
    by_contra! no
    exact (by omega : ¬ 64 ≤ Fintype.card I) (rank_one_cost a (fun i => Nat.le_of_lt_succ (no i)))
  obtain ⟨i,hi⟩ := ex
  let L := (a.V i).vecMulLinear.range
  have hL : 2 ≤ finrank K L := by
    rw [← rank_transpose,Matrix.rank,Matrix.mulVecLin_transpose] at hi
    exact hi
  let g := (LinearMap.proj i).comp (word a η J)
  let P := g.ker
  have hp : 2 ≤ finrank K P := by
    have h1 := g.finrank_range_add_finrank_ker
    have h2 := g.range.finrank_le
    rw [show finrank K (P3 K) = 3 by simp [P3]] at h1
    rw [finrank_self] at h2
    unfold P
    omega
  have mem (u : P) (z : Z3 a η J) : family a η J z u.val ∈ smallRows η L := by
    by_cases h0 : u.val = 0
    · rw [h0,map_zero]; exact Submodule.zero_mem _
    rw [smallRows,Submodule.mem_iInf]
    intro v
    exact mem_blocked.mp (wide_fixed a η J R fr hz u.val h0 (bad u.val h0) i u.property v.property) z
  let T : P →ₗ[K] Z3 a η J →ₗ[K] smallRows η L :=
    { toFun := fun u => ((family a η J).flip u.val).codRestrict _ (mem u)
      map_add' := by intro x y; apply LinearMap.ext; intro z; exact Subtype.ext (map_add (family a η J z) x.val y.val)
      map_smul' := by intro c x; apply LinearMap.ext; intro z; exact Subtype.ext (map_smul (family a η J z) c x.val) }
  have nz := family_nz a η J fr.hη (rows_inj J R fr.hR) fr.h1 fr.hnz
  have tnz (z : Z3 a η J) (u : P) (he : T.flip z u = 0) : z = 0 ∨ u = 0 :=
    (nz z u.val (congrArg Subtype.val he)).imp_right (fun h => Subtype.ext h)
  let _ : AddCommGroup (smallRows η L) := Submodule.addCommGroup
    (R := K) (M := V K →ₗ[K] coordinateHyperplane η) (smallRows η L)
  have h6 : finrank K (smallRows η L) ≤ 6 :=
    (smallRows_dim η fr.hη L).trans
      (le_trans (Nat.mul_le_mul_right 3 (Nat.sub_le_sub_left hL 4)) (by decide))
  exact six_impossible (K := K) (X := ↥(Z3 a η J)) (P := ↥P) (Y := ↥(smallRows η L))
    T hz h6 hp tnz

end
end Rank38
