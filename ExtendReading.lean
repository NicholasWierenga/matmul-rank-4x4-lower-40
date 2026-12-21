module

public import CommonFactor
public import CubicLine

@[expose] public section

/-! Extend the common-factor identity to every incident pair.
The input row and annihilator are each moved linearly along
the same pencil of centers. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)

variable {a η} {S : Set (V K)} {F : Factor a η}
namespace Incidence
variable (B : Incidence a η S F)


omit [Fintype I] in
theorem proj_orth (a x y : V K) : x ⬝ᵥ rowProject a x y = 0 := by
  change x ⬝ᵥ ((a ⬝ᵥ x) • y - (x ⬝ᵥ y) • a) = 0
  rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    dotProduct_comm x a,mul_comm,sub_self]

omit [Fintype I] in
theorem proj_fixed (a x y : V K) (unit : a ⬝ᵥ x = 1) (orth : x ⬝ᵥ y = 0) :
    rowProject a x y = y := by
  change (a ⬝ᵥ x) • y - (x ⬝ᵥ y) • a = y
  rw [unit,one_smul,orth,zero_smul,sub_zero]

theorem general_extension [Infinite K] {X : Type*} [AddCommGroup X] [Module K X]
    (R : V K →ₗ[K] V K →ₗ[K] V K →ₗ[K] X) (L : X)
    (D : End K (V K)) (inj : Function.Injective D)
    (T : Set (V K)) (nonempty : T.Nonempty) (f : V K) (fn : f ≠ 0)
    (op : ∀ g ∈ T, Set.Finite {t : K | g+t • f ∉ T})
    (h : ∀ g ∈ T, ∀ u : V K, g ⬝ᵥ u = 0 → ∀ s : V K, s ⬝ᵥ D u = 0 →
      R g u s ∈ Submodule.span K {L})
    (u : V K) (un : u ≠ 0) (hu : f ⬝ᵥ u = 0) (s : V K) (hs : s ⬝ᵥ D u = 0) :
    R f u s ∈ Submodule.span K {L} := by
  obtain ⟨g,hg⟩ := nonempty
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ fn
  obtain ⟨y,hy⟩ := exists_dotProduct_eq_one _ (show D u ≠ 0 from
    fun e => un (inj (e.trans (map_zero _).symm)))
  let U : End K (V K) := (rowProject x).flip u
  let Z : End K (V K) := ((rowProject y).flip s).comp (D.comp U)
  have orth1 (p : V K) : p ⬝ᵥ U p = 0 := proj_orth x p u
  have orth2 (p : V K) : Z p ⬝ᵥ D (U p) = 0 := (dotProduct_comm (Z p) (D (U p))).trans
    (proj_orth y (D (U p)) s)
  have uf : U f = u := proj_fixed x f u hx hu
  have zf : Z f = s := by
    change rowProject y (D (U f)) s = s
    rw [uf]
    exact proj_fixed y (D u) s hy ((dotProduct_comm (D u) s).trans hs)
  have last : R f (U f) (Z f) ∈ Submodule.span K {L} := by
    refine trilinear_line (W:=X) R g f (U g) (U f) (Z g) (Z f)
      _ (op g hg) (Submodule.span K {L}) ?_
    intro t ht
    rw [show U g + t • U f = U (g+t • f) by rw [map_add,map_smul],
      show Z g + t • Z f = Z (g+t • f) by rw [map_add,map_smul]]
    exact h (g+t • f) (not_not.mp ht) (U _) (orth1 _) (Z _) (orth2 _)
  rwa [uf,zf] at last

theorem extend_line [Infinite K] (L : B.Readings)
    (h : ∀ f ∈ B.T, ∀ u : V K, f ⬝ᵥ u = 0 → ∀ s : V K, s ⬝ᵥ F.D u = 0 →
      B.panel f u s ∈ Submodule.span K {L}) (f : V K) (hf : f ∈ B.P) (fn : f ≠ 0)
    (u : V K) (un : u ≠ 0) (hu : f ⬝ᵥ u = 0) (s : V K) (hs : s ⬝ᵥ F.D u = 0) :
    B.panel f u s ∈ Submodule.span K {L} := by
  let _ : AddCommGroup B.Readings := LinearMap.addCommGroup
  exact general_extension (X:=B.Readings) B.panel L F.D F.inv B.T B.live f fn
    (fun g hg => B.line _ hg _ hf) h u un hu s hs

end Incidence
end
end Moving39
