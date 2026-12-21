module

public import DualFirst40

@[expose] public section

/-!
# Lower bounds on full physical columns

The absence of a decomposable full second word excludes one full
column and excludes two columns whenever there are three full words.
-/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K]
section
variable {F Y : Type*} [AddCommGroup F] [Module K F] [FiniteDimensional K F]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

theorem rank_one_table [IsAlgClosed K] (df : finrank K F = 3)
    (H : Submodule K (Y →ₗ[K] F)) (large : 1 ≤ finrank K H)
    (cost : 3 * finrank K Y ≤ 3 + finrank K H) :
    ∃ h : F, h ≠ 0 ∧ ∃ φ : Dual K Y, φ ≠ 0 ∧ pure K Y F h φ ∈ H := by
  let T := (H.mkQ.compRight K).comp (pure K Y F)
  let X := (Y →ₗ[K] F) ⧸ H
  have high := H.finrank_le
  rw [Module.finrank_linearMap,df] at high
  have cap : finrank K X ≤ 3 := by
    unfold X
    rw [Submodule.finrank_quotient,Module.finrank_linearMap,df]
    omega
  by_contra! bad
  have nz (h : F) (φ : Dual K Y) (e : T h φ = 0) : h = 0 ∨ φ = 0 := by
    by_cases hn : h = 0
    · exact Or.inl hn
    exact Or.inr (by_contra (fun pn => bad h hn φ pn ((Submodule.Quotient.mk_eq_zero H).mp e)))
  let _ : Nontrivial (Dual K Y) := Module.nontrivial_of_finrank_pos (by
    rw [Subspace.dual_finrank_eq];omega)
  obtain ⟨φ,pn⟩ := exists_ne (0 : Dual K Y)
  have inj : Function.Injective (T.flip φ) :=
    (injective_iff_map_eq_zero _).mpr (fun h e => (nz h φ e).resolve_right pn)
  have dx : finrank K F = finrank K X := le_antisymm
    (LinearMap.finrank_le_finrank_of_injective inj) (cap.trans df.ge)
  let _ : Nontrivial F := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank K F)
  have low := finrank_right_le_one_of_nonsingular_bilinear dx T nz
  rw [Subspace.dual_finrank_eq] at low
  have size : finrank K X = finrank K Y * 3 - finrank K H := by
    unfold X
    rw [Submodule.finrank_quotient,Module.finrank_linearMap,df]
  omega

end

variable {I : Type*} [Fintype I] {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}

theorem full_cost [IsAlgClosed K] (rect : RectBound K 3 33) (rd : Ready a η J R f)
    (hr : Fintype.card I = 39) (small : finrank K (D3 a η J) ≤ 4)
    (high : 1 ≤ finrank K (fullZ a η)) :
    finrank K (fullZ a η) + 4 ≤ 3 * finrank K (planeValues a η) := by
  let _ : AddCommGroup (planeValues a η) :=
    Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  have big : finrank K (fullTable a η).range = finrank K (fullZ a η) :=
    LinearMap.finrank_range_of_inj (table_inj (DualGrowth.preparation rd))
  have df : finrank K (coordinateHyperplane η) = 3 :=
    Nat.add_right_cancel (hyper_dim _ rd.core.hη)
  by_contra! low
  obtain ⟨h,hn,φ,pn,z,eq⟩ := rank_one_table (K:=K) (Y:=planeValues a η)
    (F:=coordinateHyperplane η) df (fullTable a η).range (high.trans big.ge)
      ((show 3 * finrank K (planeValues a η) ≤ 3 + finrank K (fullZ a η) by omega).trans
        (Nat.add_le_add_left big.ge _))
  exact no_simple rect rd hr small h hn φ pn z eq

end
end Length39.Three
#print axioms Length39.Three.full_cost
