module

public import FourProduct344

@[expose] public section

namespace Rect33.Low.Four
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}


/-! Commutativity supplies a kernel of dimension at least five on
the next multiplication, unless the first multiplication is smaller. -/
namespace Chart
variable (c : Chart a η)
abbrev first (a : Rect K I) (η : V K) := M a η * delta a η
abbrev second (a : Rect K I) (η : V K) := M a η * first a η

def into (a : Rect K I) (η : V K) (u : Three K) :
    delta a η →ₗ[K] first a η :=
  ((LinearMap.mulLeft K (rectWord a η u)).domRestrict (delta a η)).codRestrict _
    (fun v => Submodule.mul_mem_mul (mem _) v.property)

def rel : (delta a η × delta a η) →ₗ[K] Poly (first a η) :=
  (-((into a η c.t.q).coprod (into a η c.t.r))).prod
    ((into a η c.t.p).prodMap (into a η c.t.p))

theorem rel_inj : Function.Injective c.rel := by
  rintro ⟨x,y⟩ ⟨z,w⟩ h
  have inj := Conic.coord_inj c.X c.live
  exact Prod.ext (Subtype.ext (inj (congrArg Subtype.val (congrArg Prod.fst (congrArg Prod.snd h)))))
    (Subtype.ext (inj (congrArg Subtype.val (congrArg Prod.snd (congrArg Prod.snd h)))))

theorem rel_sub : c.rel.range ≤ (c.multiply (first a η)).ker := by
  rintro _ ⟨⟨x,y⟩,rfl⟩
  change c.X * -(c.Y*x.val + c.Z'*y.val) + c.Y*(c.X*x.val) + c.Z'*(c.X*y.val) = 0
  ring

theorem rel_eq (eq : c.rel.range = (c.multiply (first a η)).ker) :
    finrank K (first a η) ≤ 2 := by
  have both (x : delta a η) : ∃ y z : delta a η, c.Z' * x.val = c.X * y.val ∧
      c.Y * x.val = c.X * z.val := by
    let v : Poly (first a η) := (0,into a η c.t.r x,-into a η c.t.q x)
    have mv : v ∈ (c.multiply (first a η)).ker := by
      change c.X*0 + c.Y*(c.Z'*x.val) + c.Z'*(-(c.Y*x.val)) = (0 : I → K)
      ring
    obtain ⟨⟨y,z⟩,e⟩ := eq.ge mv
    have ez : c.X * z.val = -(c.Y * x.val) :=
      congrArg Subtype.val (congrArg Prod.snd (congrArg Prod.snd e))
    exact ⟨y,-z,(congrArg Subtype.val (congrArg Prod.fst (congrArg Prod.snd e))).symm,
      by rw [Submodule.coe_neg,mul_neg,ez,neg_neg]⟩
  have sub : first a η ≤ (delta a η).map (LinearMap.mulLeft K c.X) := by
    unfold first
    rw [← c.mult_range]
    rintro _ ⟨⟨x,y,z⟩,rfl⟩
    obtain ⟨_,v,_,h⟩ := both y
    obtain ⟨w,_,g,_⟩ := both z
    refine ⟨_,(x+v+w).property,?_⟩
    change c.X * (x.val + v.val + w.val) = c.X*x.val + c.Y*y.val + c.Z'*z.val
    rw [mul_add,mul_add,h,g]
  exact (Submodule.finrank_mono sub).trans ((Submodule.finrank_map_le _ _).trans_eq c.sizes.1)

include c in
theorem seven : finrank K (second a η) ≤ 7 := by
  have d := (c.multiply (first a η)).finrank_range_add_finrank_ker
  rw [c.mult_range,Module.finrank_prod,Module.finrank_prod] at d
  have s := Submodule.finrank_mono c.rel_sub
  have e : finrank K c.rel.range = 4 := by
    rw [LinearMap.finrank_range_of_inj c.rel_inj,Module.finrank_prod,c.sizes.1]
  have hi : finrank K (first a η) ≤ 4 := c.sizes.2
  unfold second
  by_contra! bad
  have small := c.rel_eq (Submodule.eq_of_le_of_finrank_le c.rel_sub (by omega))
  omega

end Chart

end
end Rect33.Low.Four
#print axioms Rect33.Low.Four.Chart.seven

