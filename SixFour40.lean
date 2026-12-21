module

public import DataOnOpen40
public import ImageFour39
public import QuietBudget

@[expose] public section

/-! A short full dual space forces exactly four physical values when
the full conductor has dimension six. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}

open High39.Last High39.Planes

omit [Fintype I] in
theorem chart_image_four [IsAlgClosed K] {Y : Type*} [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    (Q : V K →ₗ[K] V K →ₗ[K] Y)
    (H : Submodule K (V K)) (dh : finrank K H = 3)
    (cap : ∀ u ∈ H, u ≠ 0 → finrank K (Q u).ker ≤ 1)
    (Z : Submodule K Y)
    (sub : ∀ u ∈ H, (Q u).range ≤ Z) : 4 ≤ finrank K Z := by
  by_contra! small
  have high (u : H) (un : u ≠ 0) : 3 ≤ finrank K (Q u.val).range := by
    have k := cap u.val u.property (fun h => un (Subtype.ext h))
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

theorem below_five [IsAlgClosed K] (G : Window a η S n) (hr : Fintype.card I = 39)
    (low : finrank K (dualTest a η).range ≤ 25)
    (v : V K) (hv : finrank K (response a η v).ker ≤ 1) :
    finrank K (planeValues a η) ≤ 4 := by
  have upper := full_five G.prep hr
  by_contra! bad
  have d : finrank K (planeValues a η) = 5 := by omega
  obtain ⟨f,hf⟩ := G.live
  obtain ⟨_,c,J,R,_,rd,_⟩ := G.center _ hf
  obtain ⟨u,un,b,bn,kill⟩ := five_singular d J
  have vn : u ᵥ* J ≠ 0 := fun h => un (rows_inj _ _ rd.core.hR (h.trans J.vecMulLinear.map_zero.symm))
  have high := evaluation_three rd hr un bn
  unfold evaluatedDual at high
  rw [same_dual] at high
  have small := combined_row vn kill
  let _ : AddCommGroup (Double K) := LinearMap.addCommGroup
  have sub := combined_sub (a:=a) G.prep.hη
  have le := inf_le_inf_left (α:=Submodule K (Double K)) (readAt (u ᵥ* J) b).ker sub
  rw [inf_comm (readAt _ _).ker,inf_comm (readAt _ _).ker] at le
  have l := Submodule.finrank_mono le
  have h := count_kernel (readAt (u ᵥ* J) b) (combined a η)
  have k := count_kernel (readAt (u ᵥ* J) b) (dualTest a η).range
  rw [combined_size d v hv] at h
  omega

theorem six_four [IsAlgClosed K] (A : Data a η S n)
    (full : finrank K (fullZ a η) = 6) (low : finrank K (dualTest a η).range ≤ 25) :
    finrank K (planeValues a η) = 4 := by
  obtain ⟨f,hf,cap⟩ := chart_cap A.win full.ge
  have fn := (A.win.center f hf).1
  have df : finrank K (coordinateHyperplane f) = 3 := Nat.add_right_cancel (hyper_dim _ fn)
  have lower := chart_image_four (K:=K) (Y:=FullOutput a η) (response a η)
    (coordinateHyperplane f) df (fun u hu un => cap u un hu)
    (planeValues a η) (fun u _ => le_iSup (fun v => (response a η v).range) u)
  obtain ⟨v,hv,vn⟩ := (coordinateHyperplane f).ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (by omega))
  exact le_antisymm (below_five A.win A.size low v (cap v vn hv)) lower

end
end Length39

#print axioms Length39.six_four
