module

public import Five344

@[expose] public section

/-! Evaluation of the dual span has codimension at most the
number of independent tests on the missing labels. -/
namespace Rect33
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
open scoped Classical
variable (a : Rect K I) (η : V K) (u : Three K)

abbrev missing := {i | rectWord a η u i = 0}

abbrev ev (u : Three K) : Double K →ₗ[K] V K →ₗ[K] Three K := LinearMap.applyₗ u

theorem active_W :
    (Submodule.span K (a.W '' (missing a η u)ᶜ)).map rowLinearEquiv.toLinearMap ≤
      (dualTest a η).range.map (ev u) := by
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  apply (Submodule.smul_mem_iff _ (show rectWord a η u i ≠ 0 from hi)).mp
  let y : I → K := Pi.single i 1
  refine ⟨dualTest a η y,⟨_,rfl⟩,?_⟩
  change rowLinearEquiv (gammaOut a (rectWord a η u * y)) = rowLinearEquiv (rectWord a η u i • a.W i)
  congr 1
  simp [gammaOut,Fintype.linearCombination_apply,y,Pi.single_apply]

theorem eval_lower :
    12 ≤ finrank K ((dualTest a η).range.map (ev u)) +
      finrank K (a.toCoefficients.supportedTests (missing a η u)) := by
  let G := (missing a η u)ᶜ
  have sub : (restrictedBeta a.rotate G).ker ≤ a.toCoefficients.supportedTests (missing a η u) := by
    intro C hc
    rw [Coefficients.mem_supportedTests]
    intro i hi
    exact congrFun (LinearMap.mem_ker.mp hc) ⟨i,hi⟩
  have lo := Submodule.finrank_mono (active_W a η u)
  rw [LinearEquiv.finrank_map_eq] at lo
  have d := (restrictedBeta a.rotate G).finrank_range_add_finrank_ker
  rw [restricted_beta_dim,Module.finrank_matrix,finrank_self,Fintype.card_fin,Fintype.card_fin] at d
  exact d.symm.le.trans (Nat.add_le_add lo (Submodule.finrank_mono sub))

end
end Rect33

#print axioms Rect33.eval_lower

