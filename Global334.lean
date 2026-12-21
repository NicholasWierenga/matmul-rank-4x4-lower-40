module

public import Good334
public import Prop334

@[expose] public section

/-! Each alternating sandwich is a fixed scalar multiple of the
reference pencil, modulo scalar matrices. The multiplier does not
depend on the chosen member of the pencil. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]

def center (g y : P K) : End3 K →ₗ[K] End3 K :=
  LinearMap.id - (((dotProductBilin K K g).comp (LinearMap.applyₗ y)).smulRight LinearMap.id)

theorem center_apply (g y : P K) (B : End3 K) :
    center g y B = B - (g ⬝ᵥ B y) • LinearMap.id := rfl

theorem center_kills (g y : P K) (hy : g ⬝ᵥ y = 1) (b : K) :
    center g y (b • LinearMap.id) = 0 := by
  rw [center_apply,LinearMap.smul_apply,LinearMap.id_apply,dotProduct_smul,hy,smul_eq_mul,
    mul_one,sub_self]

namespace Anchor
variable {a : Alg K I} {L : PencilSpace K} (p : Anchor a L)

theorem normal : ∃ g y : P K, g ⬝ᵥ y = 1 ∧ ∀ x ∈ p.X, g ⬝ᵥ x = 0 := by
  have n : coordinateOrthogonal p.X ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by
    rw [finrank_coordinateOrthogonal,p.dim,Fintype.card_fin])
  obtain ⟨g,hg,gn⟩ := (coordinateOrthogonal p.X).ne_bot_iff.mp n
  obtain ⟨y,hy⟩ := exists_dotProduct_eq_one _ gn
  exact ⟨g,y,(dotProduct_comm _ _).trans hy,fun x hx =>
    (dotProduct_comm g x).trans (show x ⬝ᵥ g = 0 from hg x hx)⟩

variable [IsAlgClosed K] (h : Dense (Chosen a L 3))
include h

theorem standard (i : I) (x : P K) :
    ∃ k : K, ∀ D ∈ L.space, ∃ c : K, mix a i x D = k • p.A D + c • LinearMap.id := by
  obtain ⟨g,y,hy,hg⟩ := p.normal
  let B := (center g y).comp (mix a i x)
  have good (D : Col K) (hd : D ∈ L.space) (gd : p.Good D) :
      ∃ k : K, B D = k • p.A D := by
    obtain ⟨k,c,hc⟩ := affine p.X p.dim (p.A D) (mix a i x D) gd.1
      (triple_mix a L h D hd p.i i p.t x) gd.2
    have eq : center g y (p.A D) = p.A D := by
      rw [center_apply,hg _ (p.into D ⟨y,rfl⟩),zero_smul,sub_zero]
    exact ⟨k,by rw [show B D = center g y (mix a i x D) from rfl,hc,map_add,map_smul,eq,
      center_kills _ _ hy,add_zero]⟩
  obtain ⟨D,hd,dn,gd,E,he,ed,ge,F,hf,fd,fe,gf⟩ := p.three_good
  obtain ⟨k,all⟩ := common_scale L p.A B p.nonzero D E F hd he hf dn ed fd fe
    (good _ hd gd) (good _ he ge) (good _ hf gf)
  exact ⟨k,fun G hG => ⟨g ⬝ᵥ mix a i x G y,sub_eq_iff_eq_add.mp (all _ hG)⟩⟩

end Anchor
end
end Rank334

#print axioms Rank334.Anchor.standard
