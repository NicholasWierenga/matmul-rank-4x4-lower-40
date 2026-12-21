module

public import SingularReads
public import CommonLines

@[expose] public section

/-! A full column which factors on an open set of projections is
either zero or invertible. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)

variable (D : End K (V K))

def factorsAt (f : V K) : Prop :=
  ∃ g : coordinateHyperplane η, g ≠ 0 ∧ ∀ i : I, ∀ u : V K, f ⬝ᵥ u = 0 →
    words a η u i = 0 → a.toCoefficients.beta (vecMulVec (D u) g.val) i = 0

theorem no_singular [Infinite K] (prep : Prepared a η) (dn : D ≠ 0)
    (S : Set (V K)) (line : OpenLine K S) (ne : S.Nonempty)
    (factors : ∀ f ∈ S, factorsAt a η D f) :
    Function.Injective D := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro p hp
  by_contra pn
  let J := {i : I | p ⬝ᵥ pts a η i ≠ 0}
  let A := fun i : J => reading a η D i.val
  let q := fun i : J => pts a η i.val
  have active (g : coordinateHyperplane η) (gn : g ≠ 0) : ∃ i, A i g ≠ 0 := by
    by_contra! no
    apply dn
    apply LinearMap.ext
    intro u
    exact active_readings a η D prep p pn g gn u (fun i hi => by
      rw [show reading a η D i g = 0 from no ⟨i,hi⟩,dotProduct_zero])
  have sz : finrank K (coordinateHyperplane η) = 3 := by
    have h := hyper_dim η prep.hη
    omega
  have test (f : V K) (hf : f ∈ S) : ∃ g : coordinateHyperplane η,
      g ≠ 0 ∧ ∀ i, A i g ∈ Submodule.span K {along p (q i) f} := by
    obtain ⟨g,gn,hg⟩ := factors f hf
    exact ⟨g,gn,fun i => reading_cut _ _ _ p f hp _ i.property g (hg _)⟩
  obtain ⟨i,inj,g,gn,r,rn,col⟩ := common_lines p q A pn (fun i => i.property) sz
    (fun _ => reading_into _ _ _ hp _) active S line ne test
  have kills (u : V K) (hu : u ⬝ᵥ r = 0) : D u = 0 := by
    apply active_readings a η D prep p pn g gn
    intro j hj
    change u ⬝ᵥ A ⟨j,hj⟩ g = 0
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (col ⟨j,hj⟩)
    rw [← hc,dotProduct_smul,hu,smul_zero]
  have le : (A i).range ≤ Submodule.span K {r} := by
    rintro _ ⟨x,rfl⟩
    apply line_of_kill
    intro u hu
    unfold A
    rw [reading_dot,kills u hu,zero_vecMulVec,map_zero]
    rfl
  have dim := Submodule.finrank_mono le
  rw [LinearMap.finrank_range_of_inj inj,sz,finrank_span_singleton rn] at dim
  omega

end
end Moving39

#print axioms Moving39.no_singular
