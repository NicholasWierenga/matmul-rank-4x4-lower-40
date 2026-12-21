module

public import TraceSupport39

@[expose] public section

/-! Contracting a combined reading with the center removes the
diagonal. Each zero label gives a scalar reading of the response. -/
namespace Length39.Projected
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last High39.Tests

open scoped Classical

abbrev Value (a : Square K I) (η f : V K) := Dual K (projectedMaps a η f)

structure Drop (a : Square K I) (η : V K) (S : Set (V K)) (f : V K)
    (w : coordinateHyperplane f) : Prop where
  window : Window a η S 7
  size : Fintype.card I = 39
  center : f ∈ S
  regular : RegularOutput a f
  theory : ChartProfile a η f
  dim : finrank K (projectedMaps a η f) = 5
  nz : w ≠ 0
  kernel : (rowQ a η f w).ker ≠ ⊥

namespace Drop
variable [IsAlgClosed K] {w : coordinateHyperplane f} (B : Drop a η S f w)
include B

omit [IsAlgClosed K] in
theorem val_dim : finrank K (Value a η f) = 5 :=
  dual_size _ B.dim

theorem readings (i : I) (hi : words a η w.val i = 0) :
    ∃ R : Value a η f →ₗ[K] K, ∀ u : coordinateHyperplane f, ∀ x : V K,
      R (rowQ a η f u x) = words a η u.val i * (x ⬝ᵥ (a.W i *ᵥ f)) := by
  have mem := blocked_labels B.theory B.dim w B.nz B.kernel i hi
  obtain ⟨_,⟨g,rfl⟩,_,⟨s,rfl⟩,e⟩ := Submodule.mem_sup.mp mem
  let T := unpack (projectedMaps a η f) g
  refine ⟨(dotProductBilin K K f).comp T,?_⟩
  intro u x
  have eq := congrArg (atPair u x) e
  rw [map_add] at eq
  change T (rowQ a η f u x) + (s ⬝ᵥ x) • u.val =
    readAt u.val x (dualTest a η (Pi.single i 1)) at eq
  rw [atom] at eq
  have h := congrArg (fun y => f ⬝ᵥ y) eq
  simp only [dotProduct_add,dotProduct_smul,show f ⬝ᵥ u.val = 0 from u.property,mul_zero,
    add_zero,smul_eq_mul] at h
  rw [dotProduct_comm f (x ᵥ* a.W i),← dotProduct_mulVec] at h
  exact h

theorem support {G : Set I} (off : ∀ i ∈ G, words a η w.val i = 0)
    (L : Submodule K (V K)) (low : finrank K L ≤ 1)
    (inL : ∀ j ∈ G, a.W j *ᵥ f ∈ L) : G.ncard ≤ 3 :=
  line_support B.window.prep B.size B.regular (B.theory.saturated B.dim)
    (B.window.center _ B.center).1 w B.nz off L low inL

end Drop
end
end Length39.Projected
#print axioms Length39.Projected.Profile.five
#print axioms Length39.Projected.Profile.saturated
#print axioms Length39.Projected.Drop.readings
#print axioms Length39.Projected.Drop.support
