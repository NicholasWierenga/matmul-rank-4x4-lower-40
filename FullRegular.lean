module

public import FullSecond
public import NoSingular

@[expose] public section

/-! At projected dimension four each full column combination is zero
or invertible. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)


theorem cuts_chart (c : I → Kˣ) (f : V K) (fn : f ≠ 0)
    (J : Chart K) (R : Test K) (rd : Ready (a.rescale c) η J R f)
    (narrow : Narrow (a.rescale c) η J) (hz : finrank K (Z3 (a.rescale c) η J) = 4)
    (D : End K (V K)) (col : fullColumn a η D) : factorsAt a η D f := by
  have cover (u : V K) (hu : f ⬝ᵥ u = 0) : ∃ v : P3 K, v ᵥ* J = u :=
    (chart_image f fn J R rd.core.hR rd.hf).ge hu
  by_cases h : restrictColumn J D = 0
  · let _ : Nontrivial (coordinateHyperplane η) := Module.nontrivial_of_finrank_pos
      (by have size := hyper_dim η rd.core.hη;omega : 0 < finrank K (coordinateHyperplane η))
    obtain ⟨g,gn⟩ := exists_ne (0 : coordinateHyperplane η)
    refine ⟨g,gn,?_⟩
    intro i u hu _
    obtain ⟨v,rfl⟩ := cover u hu
    have zero : D (v ᵥ* J) = 0 := DFunLike.congr_fun h v
    rw [zero,zero_vecMulVec,map_zero]
    rfl
  obtain ⟨z,g,gn,fac⟩ := column_factor _ _ _ R rd.core hz.ge narrow.plane _
    (restrict_mem _ _ c J D col) h
  refine ⟨g,gn,?_⟩
  intro i u hu hi
  obtain ⟨v,rfl⟩ := cover u hu
  have eq : word (a.rescale c) η J v i = 0 := by
    change (a.toCoefficients.rescale c).alpha (vecMulVec η (v ᵥ* J)) i = 0
    rw [Coefficients.alpha_rescale,LinearMap.comp_apply]
    change ((c i)⁻¹ : Kˣ).val * words a η (v ᵥ* J) i = 0
    rw [hi,mul_zero]
  change (a.rescale c).toCoefficients.beta (vecMulVec (restrictColumn J D v) g.val) i = 0
  rw [← fac,beta_second,Pi.mul_apply,eq,zero_mul]

variable {a η} {S : Set (V K)}
namespace Window
variable (G : Window a η S 4)
include G

theorem invertible [IsAlgClosed K] (hr : Fintype.card I = 38)
    (D : End K (V K)) (col : fullColumn a η D) (dn : D ≠ 0) : Function.Injective D := by
  apply no_singular _ _ D G.prep dn _ G.line G.live
  intro f hf
  obtain ⟨c,J,R,rd,narrow,hz⟩ := G.narrow hr rfl f hf
  exact cuts_chart _ _ _ _ (G.center f hf).1 _ _ rd narrow hz _ col

end Window
end
end Moving39

#print axioms Moving39.Window.invertible
