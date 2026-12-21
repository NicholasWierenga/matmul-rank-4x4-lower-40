module

public import FourReadings

@[expose] public section

/-! The fixed column space has dimension at most the span of full row responses. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


theorem columns_to_response (a : Square K I) (η : V K) :
    finrank K (fullMaps a η) ≤ finrank K (planeValues a η) := by
  let _ : AddCommGroup (planeValues a η) :=
    Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  let _ : AddCommGroup (fullMaps a η) :=
    Submodule.addCommGroup (R:=K) (M:=(V K →ₗ[K] V K)) _
  let Y := V K × V K
  let R : (V K →ₗ[K] V K) →ₗ[K] (Y → K) := LinearMap.pi fun p =>
    (dotProductBilin K K p.2).comp (LinearMap.applyₗ p.1)
  have inj : Function.Injective R := by
    intro P Q h
    apply LinearMap.ext
    intro z
    funext j
    have e : Pi.single j 1 ⬝ᵥ P z = Pi.single j 1 ⬝ᵥ Q z :=
      congrFun h (z, Pi.single j 1)
    simpa using e
  let T : Dual K (planeValues a η) →ₗ[K] (Y → K) := LinearMap.pi fun p =>
    LinearMap.applyₗ (normalizedRead a η p.1 p.2)
  have sub : (fullMaps a η).map R ≤ T.range := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,y,rfl⟩
    let φ := (dotProductBilin K K y).comp
      ((LinearMap.applyₗ (M₂:=V K) (⟨z,hz⟩ : fullZ a η)).domRestrict (planeValues a η))
    refine ⟨φ,?_⟩
    funext p
    change y ⬝ᵥ (p.2 ᵥ* realize a η ⟨z,hz⟩ p.1) = p.2 ⬝ᵥ (realize a η ⟨z,hz⟩ p.1 *ᵥ y)
    rw [dotProduct_mulVec,dotProduct_comm]
  have low := (Submodule.finrank_mono sub).trans (LinearMap.finrank_range_le T)
  rw [Subspace.dual_finrank_eq,← LinearMap.range_domRestrict,
    LinearMap.finrank_range_of_inj (fun u v h => Subtype.ext (inj h))] at low
  exact low

end
end Length39.Four

#print axioms Length39.Four.columns_to_response
