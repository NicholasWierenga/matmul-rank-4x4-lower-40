module

public import FullFactor
public import ProductDefect

@[expose] public section

/-! A projected conductor of dimension at least four requires a
nonzero full conductor. -/
namespace Moving39
open Matrix Module MMRank Projection44 Rank38 Square39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I) (η : V K)

namespace Window
variable {a η} {S : Set (V K)} {n : ℕ}
variable (G : Window a η S n)
include G

theorem defect_budget [Infinite K] (f : V K) (hf : f ∈ S) (c : I → Kˣ)
    (J : Chart K) (R : Test K) (rd : Ready (a.rescale c) η J R f) :
    3*n ≤ 12 + 2*finrank K (fullZ a η) ∧
    (3*n = 12 + 2*finrank K (fullZ a η) →
      finrank K (restricted (a.rescale c) η J) + finrank K (fullZ a η) ≤ 24+n) := by
  let b := a.rescale c
  have sz (g : V K) (hg : g ∈ S) : finrank K (atZ b η g) = n :=
    (dim_rescaled a η c g).trans (G.dim g hg)
  obtain ⟨u,hu⟩ := rd.core.h1
  have one : words b η (u ᵥ* J) = 1 := hu
  have orth : (u ᵥ* J) ⬝ᵥ f = 0 := by rw [← dotProduct_mulVec,rd.hf,dotProduct_zero]
  have good := normalized_budget b η G.prep.hη S G.line n sz f hf _ one orth
  rw [← full_dim_rescale a η G.prep.hη c]
  refine ⟨good.1,?_⟩
  intro eq
  have hh := (good.2 eq) J
  have hi := chart_upper b η J G.prep.hη
  change finrank K (restricted b η J) + finrank K (fullZ b η) ≤ _
  omega

theorem defect_number [Infinite K] :
    3*n ≤ 12 + 2*finrank K (fullZ a η) := by
  obtain ⟨f,hf⟩ := G.live
  obtain ⟨_,c,J,R,_,rd,_⟩ := G.center f hf
  exact (G.defect_budget _ hf _ _ _ rd).1

theorem positive [IsAlgClosed K] (hr : Fintype.card I = 38) : fullZ a η ≠ ⊥ := by
  intro h
  have dh : finrank K (fullZ a η) = 0 := by rw [h,finrank_bot]
  have cap := G.defect_number
  have four := (G.bounds hr).1
  have eq : n = 4 := by omega
  obtain ⟨f,hf⟩ := G.live
  obtain ⟨c,J,R,rd,narrow,_⟩ := G.narrow hr eq f hf
  have upper := (G.defect_budget _ hf _ _ _ rd).2 (by omega)
  have low := narrow.extra
  omega

theorem fixed_factor [IsAlgClosed K] (hr : Fintype.card I = 38) (hn : n = 4) :
    Nonempty (Factor a η) := by
  subst n
  exact G.factor hr (G.positive hr)

end Window
end
end Moving39

#print axioms Moving39.Window.fixed_factor
