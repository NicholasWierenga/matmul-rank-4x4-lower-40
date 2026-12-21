module

public import ConstantSeven

@[expose] public section

/-! The projected dual budget loses a dimension as soon as the
projected second conductor exceeds the full one. -/
namespace Length39.Projected
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
open High39.Last High39.Tests

def chartTest (a : Square K I) (η f : V K) :=
  (restrictDual (coordinateHyperplane f).subtype).comp (dualTest a η)

abbrev chartSpan (a : Square K I) (η f : V K) :=
  High39.Last.tests a η (coordinateHyperplane f).subtype

theorem chart_eq : chartSpan a η f = (chartTest a η f).range := by
  rw [chartSpan,High39.Last.tests,← LinearMap.range_comp];rfl

theorem killed {z : I → K} (all : ∀ u : V K, f ⬝ᵥ u = 0 → answer a η u z = 0) :
    z ∈ (chartTest a η f).ker := by
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro x
  change rowLinearEquiv (answer a η u.val z) x = 0
  rw [all _ u.property,map_zero,LinearMap.zero_apply]

theorem chart_cap (prep : Prepared a η) (hr : Fintype.card I = 39) (f : V K)
    (jump : finrank K (fullZ a η) < finrank K (atZ a η f)) :
    finrank K (chartSpan a η f) ≤ 26 := by
  let T := chartTest a η f
  have lt : B0 a η < T.ker := by
    have le : B0 a η ≤ T.ker := fun _ hz => killed (fun u _ => quiet_iff.mp (base_quiet prep hz) u)
    apply lt_of_le_not_ge le
    intro back
    apply jump.not_ge
    apply Submodule.finrank_mono
    intro z hz
    rw [fullZ_iff _ _ prep.hη]
    intro v
    apply back
    apply killed
    rw [← global_fibre] at hz
    exact fun u hu => kill prep hz v u hu
  have lo := Submodule.finrank_lt_finrank_of_lt lt
  rw [b_dim _ _ prep.hη] at lo
  have dim := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=I → K)
    (V₂:=Space K (coordinateHyperplane f)) T
  rw [Module.finrank_fintype_fun_eq_card,hr] at dim
  rw [chart_eq]
  change finrank K T.range ≤ 26
  omega

theorem high [Infinite K] (G : Window a η S 7) (hr : Fintype.card I = 39)
    (hf : f ∈ S) (w : coordinateHyperplane f) (wn : w ≠ 0) :
    finrank K (rowQ a η f w).ker ≤ 1 := by
  obtain ⟨p,_,_,_,_,live,_,pf,_⟩ := pair_of_units G hr hf
  have rn : w.val ≠ 0 := fun h => wn (Subtype.ext h)
  have fp : f ⬝ᵥ p = 0 := (dotProduct_comm _ _).trans pf
  have bound := occupied G.prep (atZ a η f) rn live
    (fun _ hz => (atZ_iff _ _ _ _).mp hz _ w.property)
    (fun _ hz => (atZ_iff _ _ _ _).mp hz _ fp)
    (rowQ a η f w).ker (by
      intro z hz x hx
      apply blocked_matrix
      intro y
      exact DFunLike.congr_fun (LinearMap.mem_ker.mp hx) ⟨_,projected_in hz y⟩)
  rw [G.dim _ hf] at bound
  exact (show ∀ k : ℕ, 7 ≤ (4-k)*3 → k ≤ 1 by omega) _ bound

theorem eval [Infinite K] (G : Window a η S n) (hr : Fintype.card I = 39)
    (hf : f ∈ S) (w : coordinateHyperplane f) (wn : w ≠ 0) (b : V K) (bn : b ≠ 0) :
    3 ≤ finrank K ((chartSpan a η f).map (atPair w b)) := by
  obtain ⟨fn,c,J,R,_,rd,_⟩ := G.center f hf
  rw [chartSpan,at_tests]
  obtain ⟨u,hu⟩ := (chart_image f fn J R rd.core.hR rd.hf).ge w.property
  have un : u ≠ 0 := fun h => wn (Subtype.ext (hu.symm.trans (by rw [h,map_zero];rfl)))
  change 3 ≤ finrank K (evaluatedDual a η w.val b)
  rw [← hu,evaluatedDual,← same_dual c]
  exact evaluation_three rd hr un bn

end
end Length39.Projected
