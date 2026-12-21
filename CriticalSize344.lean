module

public import CriticalPair344
public import Shorten344

@[expose] public section

/-! The mixed product is a one-dimensional extension of the
two-column second code. Its dimension and both factor dimensions
are forced by the product inequality. -/
namespace Rect33.Two
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]

variable {a : Rect K I} {η θ : V K} (q : Window a η θ)

include q

theorem Window.exact_size (y : I → K) (hy : y ∈ quiet a η θ) (v : Three K)
    (nt : family a θ y v ≠ 0) :
    product a η θ = sharedB a η θ ⊔ Submodule.span K {rectWord a θ v * y} ∧
    finrank K (product a η θ) = 9 ∧ finrank K (quiet a η θ) = 4 := by
  let w := rectWord a θ v * y
  have hw : w ∈ product a η θ := Submodule.mul_mem_mul
    (show rectWord a θ v ∈ plane a η θ from Submodule.mem_sup_right ⟨v,rfl⟩) hy
  have wn : w ≠ 0 := fun z =>
    nt (show dualTest a θ w = 0 by rw [z,map_zero])
  let L := sharedB a η θ ⊔ Submodule.span K {w}
  have cap : finrank K L ≤ 9 := by
    have e := Submodule.finrank_sup_add_finrank_inf_eq (sharedB a η θ) (Submodule.span K {w})
    rw [finrank_span_singleton wn,common_size a η θ q.nonzero q.out] at e
    unfold L
    omega
  have sub : product a η θ ≤ L := by
    intro x hx
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
      (q.lies_on y hy v nt (Submodule.mem_map_of_mem hx))
    have res : x - c • w ∈ sharedB a η θ := by
      apply q.same
      refine ⟨plane_silent a η θ (Submodule.sub_mem _ hx (Submodule.smul_mem _ _ hw)),?_⟩
      apply LinearMap.mem_ker.mpr
      have e : dualTest a θ (x - c • w) + dualTest a θ (c • w) =
          dualTest a θ x := by rw [← map_add,sub_add_cancel]
      rw [map_smul,show c • dualTest a θ w = _ from hc] at e
      apply LinearMap.ext
      intro u
      apply LinearMap.ext
      intro x'
      funext i
      have he := congrArg (fun T : Double K => T u x' i) e
      exact (add_eq_right.mp (show dualTest a θ (x - c • w) u x' i + dualTest a θ x u x' i =
        dualTest a θ x u x' i from he))
    exact Submodule.mem_sup.mpr ⟨_,res,_,Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,sub_add_cancel _ _⟩
  have lo := q.growth
  have d := q.low
  have hi := (Submodule.finrank_mono sub).trans cap
  exact ⟨Submodule.eq_of_le_of_finrank_le sub (cap.trans (by omega)),by omega,by omega⟩

theorem Window.critical :
    Critical (plane a η θ) (quiet a η θ) ∧ finrank K (quiet a η θ) = 4 ∧
      sharedB a η θ ≤ product a η θ := by
  obtain ⟨y,hy,v,nt⟩ := q.nonzero_family
  obtain ⟨eq,d,s⟩ := q.exact_size y hy v nt
  refine ⟨⟨q.quiet_nz,?_⟩,s,by rw [eq];exact le_sup_left⟩
  change finrank K (product a η θ) + 1 = _
  rw [d,s,plane_size a η θ q.nonzero q.out]

end
end Rect33.Two

#print axioms Rect33.Two.Window.critical

