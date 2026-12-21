module

public import Defect
public import RescaledCenter

@[expose] public section

/-! Images of the multiplication defect on the second word space. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)

abbrev QuotB := (I → K) ⧸ B0 a η

def defect : B0 a η →ₗ[K] V K →ₗ[K] QuotB a η where
  toFun z := (B0 a η).mkQ.comp ((LinearMap.mulRight K z.val).comp (words a η))
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro u
    change (B0 a η).mkQ (words a η u * (x.val+y.val)) =
      (B0 a η).mkQ (words a η u * x.val) + (B0 a η).mkQ (words a η u * y.val)
    rw [mul_add,map_add]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro u
    change (B0 a η).mkQ (words a η u * (c • x.val)) =
      c • (B0 a η).mkQ (words a η u * x.val)
    rw [mul_smul_comm,map_smul]

theorem defect_zero (z : B0 a η) (u : V K) :
    defect a η z u = 0 ↔ words a η u * z.val ∈ B0 a η :=
  Submodule.Quotient.mk_eq_zero _

theorem fibre_dim (r : V K) (one : words a η r = 1) (f : V K) (orth : f ⬝ᵥ r = 0) :
    finrank K (fibre (defect a η) f) = finrank K (atZ a η f) := by
  have eq : (fibre (defect a η) f).map (B0 a η).subtype = atZ a η f := by
    ext z
    rw [atZ_iff]
    constructor
    · rintro ⟨x,hx,rfl⟩ u hu
      exact (defect_zero _ _ _ _).mp (hx u hu)
    · intro hz
      have mem := hz r orth
      rw [one,one_mul] at mem
      exact ⟨⟨z,mem⟩,fun u hu => (defect_zero _ _ _ _).mpr (hz u hu),rfl⟩
  rw [← eq,Submodule.finrank_map_subtype_eq]

theorem core_dim (hn : η ≠ 0) (r : V K) (one : words a η r = 1) :
    finrank K (defect a η).ker = finrank K (fullZ a η) := by
  have eq : (defect a η).ker.map (B0 a η).subtype = fullZ a η := by
    ext z
    rw [fullZ_iff _ _ hn]
    constructor
    · rintro ⟨x,hx,rfl⟩ u
      exact (defect_zero _ _ _ _).mp (DFunLike.congr_fun (LinearMap.mem_ker.mp hx) u)
    · intro hz
      have mem := hz r
      rw [one,one_mul] at mem
      refine ⟨⟨z,mem⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
      apply LinearMap.ext
      intro u
      exact (defect_zero _ _ _ _).mpr (hz u)
  rw [← eq,Submodule.finrank_map_subtype_eq]

theorem b_dim (hn : η ≠ 0) : finrank K (B0 a η) = 12 := by
  have hf : finrank K (coordinateHyperplane η) = 3 := by have h := hyper_dim η hn;omega
  rw [B0,a.finrank_betaInto,hf,Fintype.card_fin]

theorem full_dim_rescale (hn : η ≠ 0) (c : I → Kˣ) :
    finrank K (fullZ (a.rescale c) η) = finrank K (fullZ a η) := by
  have eq : fullZ (a.rescale c) η = (fullZ a η).map (coordinateScale c).toLinearMap := by
    ext x
    obtain ⟨z,rfl⟩ := (coordinateScale c).surjective x
    have e : coordinateScale c z ∈ fullZ (a.rescale c) η ↔ z ∈ fullZ a η := by
      rw [fullZ_iff _ _ hn,fullZ_iff _ _ hn]
      simp_rw [rescale_product]
      rfl
    rw [e]
    exact ⟨fun h => ⟨z,h,rfl⟩,fun ⟨y,hy,he⟩ => (coordinateScale c).injective he ▸ hy⟩
  rw [eq,LinearEquiv.finrank_map_eq]

end
end Moving39
