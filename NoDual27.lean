module

public import FreePlane40

@[expose] public section

/-! At full dual rank 27 a square contraction pencil yields a
two-column incidence on every projective line. -/
namespace Length39.DoubleColumn
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η θ : V K} {S : Set (V K)} {n : ℕ} {y : I → K}


def contractions (a : Square K I) (η : V K) :
    V K →ₗ[K] fullZ a η →ₗ[K] Dual K (planeValues a η) where
  toFun := contract a η
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    apply LinearMap.ext
    intro u
    exact add_dotProduct x y (fullTable a η z u).val
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro z
    apply LinearMap.ext
    intro u
    exact smul_dotProduct c x (fullTable a η z u).val

omit [Fintype I] in
theorem plane_kernel [IsAlgClosed K]
    {X Y : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    (U : Submodule K (V K)) (du : 2 ≤ finrank K U)
    (F : V K →ₗ[K] X →ₗ[K] Y) (many : finrank K Y ≤ finrank K X)
    (pos : 0 < finrank K X) :
    ∃ θ ∈ U, θ ≠ 0 ∧ ∃ z, z ≠ 0 ∧ F θ z = 0 := by
  by_contra! no
  obtain ⟨u,hu,un⟩ := (Submodule.ne_bot_iff _).mp
    (Submodule.one_le_finrank_iff.mp (show 1 ≤ finrank K U by omega))
  let _ : Nontrivial X := Module.nontrivial_of_finrank_pos pos
  have inj : Function.Injective (F u) :=
    (injective_iff_map_eq_zero _).mpr (fun x e => by_contra (fun xn => no u hu un x xn e))
  have dim := le_antisymm (LinearMap.finrank_le_finrank_of_injective inj) many
  have nz (z : X) (θ : U) (e : (F.domRestrict U).flip z θ = 0) : z = 0 ∨ θ = 0 := by
    by_cases t : θ.val = 0
    · exact Or.inr (Subtype.ext t)
    exact Or.inl (by_contra (fun zn => no θ.val θ.property t z zn e))
  have tiny := finrank_right_le_one_of_nonsingular_bilinear dim (F.domRestrict U).flip nz
  omega

end
end Length39.DoubleColumn


namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open DoubleColumn
variable {K I : Type*} [Field K] [Fintype I] [IsAlgClosed K]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}

theorem no_dual_27 (A : Data a η S n) (rect : RectBound K 3 33)
    (pos : 0 < finrank K (planeValues a η))
    (many : finrank K (planeValues a η) ≤ finrank K (fullZ a η))
    (high : finrank K (dualTest a η).range = 27) : False := by
  let _ : AddCommGroup (planeValues a η) :=
    Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  have B := scene_of_data A rect
  have small : finrank K (dualTest a η).ker ≤ 15 := by
    rw [full_kernel A.win.prep.hη A.size high,b_dim _ _ A.win.prep.hη]
    decide
  obtain ⟨H,P⟩ := plane_exists A.win.prep.hη
  obtain ⟨U,sub,du,no⟩ := plane_free B small P ⊥ (by rw [finrank_bot];decide)
  obtain ⟨θ,ht,tn,z,zn,hz⟩ := plane_kernel U du (contractions a η)
    (by rw [Subspace.dual_finrank_eq];exact many) (pos.trans_le many)
  have mem : z.val ∈ retained a η θ := ⟨z,hz,rfl⟩
  apply (no _ ht tn).2 z.val
  exact ⟨P.free _ (sub ht) tn,fun e => zn (Subtype.ext e),
    conductor_le_of_one_mem _ _ A.win.prep.h1 z.property,
    fun x => retained_product A.win.prep.hη A.size high θ
      (Submodule.mul_mem_mul ⟨x,rfl⟩ mem)⟩

end Length39
#print axioms Length39.no_dual_27
