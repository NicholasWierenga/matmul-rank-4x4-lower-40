module

public import PlaneExclusion

@[expose] public section

/-! The column maps from the second conductor are all injective
unless zero, because each projected row evaluation is onto. -/
namespace Square39
open Matrix Module MMRank Projection44
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

variable (η : V K) (J : Chart K)

abbrev ColMap (K : Type*) [Field K] := P3 K →ₗ[K] V K

def column (z : Z3 a η J) (x : V K) : ColMap K :=
  ((mulVecBilin K K).flip x).comp (second a η J z)

def compatible (D : ColMap K) : Prop :=
  ∀ C ∈ projected a η J, ∀ u v, (u ᵥ* C) ⬝ᵥ D v = (v ᵥ* C) ⬝ᵥ D u

def ontoRows : Prop := ∀ u : P3 K, u ≠ 0 → Function.Surjective (Rank38.evalH a η J u)

theorem column_compatible (hη : η ≠ 0) (z : Z3 a η J) (x : V K) :
    compatible a η J (column a η J z x) := by
  rintro _ ⟨C,hc,rfl⟩ u v
  change (u ᵥ* (J*C)) ⬝ᵥ (second a η J z v *ᵥ x) =
    (v ᵥ* (J*C)) ⬝ᵥ (second a η J z u *ᵥ x)
  rw [dotProduct_mulVec,dotProduct_mulVec,← vecMul_vecMul u J C,← vecMul_vecMul v J C,
    symmetry a η J hη C hc z u v]

theorem sum_compatible (D E : ColMap K) (d : compatible a η J D) (e : compatible a η J E)
    (s t : K) : compatible a η J (s • D + t • E) := by
  intro C hc u v
  rw [LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,dotProduct_add,dotProduct_add,
    dotProduct_smul,dotProduct_smul,dotProduct_smul,dotProduct_smul,d _ hc u v,e _ hc u v]

theorem injective_compatible (onto : ontoRows a η J) (D : ColMap K)
    (d : compatible a η J D) (dn : D ≠ 0) : Function.Injective D := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  by_contra hn
  apply dn
  apply LinearMap.ext
  intro v
  funext i
  obtain ⟨C,hC⟩ := onto u hn (Pi.single i 1)
  change u ᵥ* C.val = Pi.single i 1 at hC
  have e := d _ C.property u v
  rwa [hC,single_dotProduct,one_mul,hu,dotProduct_zero] at e

theorem any_column (R : Test K) (fr : Frame a η J R) (hz : finrank K (Z3 a η J) = 3) :
    ∃ z x, column a η J z x ≠ 0 := by
  let _ : Nontrivial (Z3 a η J) := Module.nontrivial_of_finrank_pos (by rw [hz];decide)
  obtain ⟨z,zn⟩ := exists_ne (0 : Z3 a η J)
  obtain ⟨u,un⟩ := exists_ne (0 : P3 K)
  have nz := family_nz a η J fr.hη (rows_inj J R fr.hR) fr.h1 fr.hnz
  by_contra! h
  have sm : second a η J z u = 0 := by
    ext i j
    have e : second a η J z u *ᵥ Pi.single j 1 = 0 :=
      DFunLike.congr_fun (h z (Pi.single j 1)) u
    simpa using congrFun e i
  have eq : family a η J z u = 0 := by
    apply LinearMap.ext
    intro r
    apply Subtype.ext
    change r ᵥ* second a η J z u = 0
    rw [sm,vecMul_zero]
  exact un ((nz z u eq).resolve_left zn)

end
end Square39
