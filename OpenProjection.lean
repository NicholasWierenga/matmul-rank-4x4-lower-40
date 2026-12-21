module

public import RescaledCenter
public import OpenRank

@[expose] public section

/-! Intersect any open set of centers with a chart on which the
projected conductor cannot grow. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)

variable (r : V K)

def rowProject : V K →ₗ[K] End K (V K) where
  toFun f := (r ⬝ᵥ f) • LinearMap.id - (dotProductBilin K K f).smulRight r
  map_add' := by
    intro f g
    apply LinearMap.ext
    intro u
    change (r ⬝ᵥ (f+g)) • u - ((f+g) ⬝ᵥ u) • r =
      ((r ⬝ᵥ f) • u-(f ⬝ᵥ u) • r) + ((r ⬝ᵥ g) • u-(g ⬝ᵥ u) • r)
    rw [dotProduct_add,add_dotProduct,add_smul,add_smul]
    abel
  map_smul' := by
    intro c f
    apply LinearMap.ext
    intro u
    change (r ⬝ᵥ (c • f)) • u - ((c • f) ⬝ᵥ u) • r =
      c • ((r ⬝ᵥ f) • u-(f ⬝ᵥ u) • r)
    rw [dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul,mul_smul,mul_smul,smul_sub]

omit [Fintype I] in
theorem row_range (f : V K) (hn : r ⬝ᵥ f ≠ 0) :
    (rowProject r f).range = coordinateHyperplane f := by
  ext u
  constructor
  · rintro ⟨x,rfl⟩
    change f ⬝ᵥ ((r ⬝ᵥ f) • x - (f ⬝ᵥ x) • r) = 0
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      dotProduct_comm f r,mul_comm,sub_self]
  · intro hu
    refine ⟨(r ⬝ᵥ f)⁻¹ • u,?_⟩
    rw [map_smul]
    change (r ⬝ᵥ f)⁻¹ • ((r ⬝ᵥ f) • u - (f ⬝ᵥ u) • r) = u
    rw [show f ⬝ᵥ u = 0 from hu,zero_smul,sub_zero,inv_smul_smul₀ hn]

def projectedTest : V K →ₗ[K] (I → K) →ₗ[K] V K →ₗ[K] ((I → K) ⧸ B0 a η) where
  toFun f :=
    { toFun := fun z => (B0 a η).mkQ.comp ((LinearMap.mulRight K z).comp
        ((words a η).comp (rowProject r f)))
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro u
        change (B0 a η).mkQ (words a η (rowProject r f u)*(x+y)) =
          (B0 a η).mkQ (words a η (rowProject r f u)*x) +
          (B0 a η).mkQ (words a η (rowProject r f u)*y)
        rw [mul_add,map_add]
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro u
        change (B0 a η).mkQ (words a η (rowProject r f u)*(c • x)) =
          c • (B0 a η).mkQ (words a η (rowProject r f u)*x)
        rw [mul_smul_comm,map_smul] }
  map_add' := by
    intro f g
    apply LinearMap.ext
    intro z
    simp only [map_add,LinearMap.comp_add]
    rfl
  map_smul' := by
    intro c f
    apply LinearMap.ext
    intro z
    simp only [map_smul,LinearMap.comp_smul,RingHom.id_apply]
    rfl

theorem projected_ker (f : V K) (hn : r ⬝ᵥ f ≠ 0) :
    (projectedTest a η r f).ker = atZ a η f := by
  ext z
  rw [LinearMap.mem_ker,atZ_iff]
  constructor
  · intro h u hu
    have mem : u ∈ (rowProject r f).range := by rw [row_range r f hn];exact hu
    obtain ⟨x,rfl⟩ := mem
    exact (Submodule.Quotient.mk_eq_zero _).mp (DFunLike.congr_fun h x)
  · intro h
    apply LinearMap.ext
    intro x
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h _ ((row_range r f hn).le ⟨x,rfl⟩))

end
end Moving39
