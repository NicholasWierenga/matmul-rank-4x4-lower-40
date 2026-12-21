module

public import ConicRead344

@[expose] public section

/-! Dimensions of overlapping translates of a word space. -/
namespace Rect33.Low
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

namespace Conic
open Two

variable (X : Code K I) (s : I → K)

def prior := X ⊓ X.comap (LinearMap.mulLeft K s)
def both := X ⊔ X.map (LinearMap.mulLeft K s)

omit [Fintype I] in
theorem mem_prior {w : I → K} : w ∈ prior X s ↔ w ∈ X ∧ s*w ∈ X := Iff.rfl

theorem count :
    finrank K (both X s) + finrank K (prior X s) = 2 * finrank K X := by
  let D := LinearMap.mulLeft K s
  let T : (X × X) →ₗ[K] (I → K) := X.subtype.coprod (D.domRestrict X)
  have ran : T.range = both X s := by
    apply le_antisymm
    · rintro _ ⟨⟨u,v⟩,rfl⟩
      exact Submodule.mem_sup.mpr ⟨u.val,u.property,_,Submodule.mem_map_of_mem v.property,rfl⟩
    intro x hx
    obtain ⟨u,hu,_,⟨v,hv,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
    exact ⟨(⟨u,hu⟩,⟨v,hv⟩),rfl⟩
  let Q : T.ker →ₗ[K] I → K := (X.subtype.comp (LinearMap.snd K X X)).domRestrict T.ker
  have inj : Function.Injective Q := by
    rintro ⟨⟨u,v⟩,h⟩ ⟨⟨u',v'⟩,h'⟩ e
    have ve : v.val = v'.val := e
    change u.val + D v.val = 0 at h
    change u'.val + D v'.val = 0 at h'
    rw [ve] at h
    exact Subtype.ext (Prod.ext (Subtype.ext (add_right_cancel (h.trans h'.symm))) (Subtype.ext ve))
  have good : Q.range = prior X s := by
    apply le_antisymm
    · rintro _ ⟨⟨⟨u,v⟩,h⟩,rfl⟩
      change u.val + D v.val = 0 at h
      refine ⟨v.property,?_⟩
      change D v.val ∈ X
      rw [eq_neg_of_add_eq_zero_right h]
      exact X.neg_mem u.property
    intro v hv
    refine ⟨⟨(⟨-D v,X.neg_mem hv.2⟩,⟨v,hv.1⟩),?_⟩,rfl⟩
    exact neg_add_cancel (D v)
  have e := T.finrank_range_add_finrank_ker
  rw [ran,← LinearMap.finrank_range_of_inj inj,good,Module.finrank_prod,← two_mul] at e
  exact e

omit [Fintype I] in
theorem inside : both (prior X s) s ≤ X :=
  sup_le inf_le_left (by rintro _ ⟨w,hw,rfl⟩;exact hw.2)

theorem overlap :
    2 * finrank K (prior X s) ≤ finrank K X + finrank K (prior (prior X s) s) :=
  (count (prior X s) s).ge.trans (Nat.add_le_add_right (Submodule.finrank_mono (inside X s)) _)

end Conic
end
end Rect33.Low
#print axioms Rect33.Low.Conic.count
