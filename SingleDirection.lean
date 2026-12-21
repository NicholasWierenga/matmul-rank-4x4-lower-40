module

public import FullRegular

@[expose] public section

/-! There is at most one full column direction at projected
dimension four. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)


def actual (z : fullZ a η) (x : V K) : End K (V K) :=
  ((mulVecBilin K K).flip x).comp (realize a η z)

theorem actual_column (z : fullZ a η) (x : V K) :
    fullColumn a η (actual a η z x) := by
  let φ : Dual K (FullOutput a η) := (dotProductBilin K K x).comp (LinearMap.applyₗ z)
  refine ⟨φ,?_⟩
  intro u s
  change x ⬝ᵥ (s ᵥ* realize a η z u) = s ⬝ᵥ (realize a η z u *ᵥ x)
  rw [dotProduct_comm,dotProduct_mulVec]

theorem sub_column (D E : End K (V K)) (d : fullColumn a η D)
    (e : fullColumn a η E) (c : K) : fullColumn a η (D - c • E) := by
  obtain ⟨φ,hφ⟩ := d
  obtain ⟨ψ,hψ⟩ := e
  refine ⟨φ-c • ψ,?_⟩
  intro u s
  rw [LinearMap.sub_apply,LinearMap.smul_apply,hφ,hψ,
    LinearMap.sub_apply,LinearMap.smul_apply,dotProduct_sub,dotProduct_smul]

theorem realize_faithful (prep : Prepared a η) (z : fullZ a η)
    (kill : ∀ x, actual a η z x = 0) : z = 0 := by
  obtain ⟨B,hB,hb⟩ := prep.h1
  obtain ⟨r,hr⟩ := hyperplaneInput_surjective η prep.hη ⟨B,hB⟩
  have one : words a η r = 1 := (congrArg a.toCoefficients.alpha
    (congrArg Subtype.val hr)).trans hb
  have zero : realize a η z r = 0 := by
    ext i j
    have e : realize a η z r *ᵥ Pi.single j 1 = 0 :=
      DFunLike.congr_fun (kill (Pi.single j 1)) r
    simpa using congrFun e i
  have h := beta_realize a η z r
  rw [zero,map_zero,one,one_mul] at h
  exact Subtype.ext h.symm

theorem some_column (prep : Prepared a η) (nz : fullZ a η ≠ ⊥) :
    ∃ D : End K (V K), fullColumn a η D ∧ D ≠ 0 := by
  obtain ⟨z,hz,zn⟩ := (fullZ a η).ne_bot_iff.mp nz
  by_contra! h
  exact zn (congrArg Subtype.val (realize_faithful a η prep ⟨z,hz⟩
    (fun x => h _ (actual_column a η _ _))))

variable {a η} {S : Set (V K)}
namespace Window
variable (G : Window a η S 4)
include G

theorem proportional [IsAlgClosed K] (hr : Fintype.card I = 38)
    (D E : End K (V K)) (d : fullColumn a η D) (e : fullColumn a η E) (en : E ≠ 0) :
    ∃ c : K, D = c • E := by
  have ei := G.invertible hr E e en
  let R := LinearEquiv.ofBijective E ⟨ei,LinearMap.injective_iff_surjective.mp ei⟩
  let T : End K (V K) := R.symm.toLinearMap.comp D
  obtain ⟨c,hc⟩ := T.exists_eigenvalue
  obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
  have eq : D v = c • E v := by
    have h : R.symm (D v) = c • v := hv.apply_eq_smul
    rw [← show R (c • v) = c • E v from map_smul _ _ _,← h,R.apply_symm_apply]
  refine ⟨c,?_⟩
  by_contra ne
  have hi := G.invertible hr _ (sub_column _ _ D E d e c) (sub_ne_zero.mpr ne)
  exact hv.2 (hi (by rw [map_zero,LinearMap.sub_apply,LinearMap.smul_apply,eq,sub_self]))

end Window
end
end Moving39
