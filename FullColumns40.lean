module

public import SimpleRows40

@[expose] public section

/-! Transfer the full physical column bound to restrictions of a generic chart. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}

theorem response_to_columns (a : Square K I) (η : V K) :
    finrank K (planeValues a η) ≤ finrank K (fullMaps a η) := by
  let _ : AddCommGroup (planeValues a η) :=
    Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  let _ : AddCommGroup (fullMaps a η) :=
    Submodule.addCommGroup (R:=K) (M:=Maps K) _
  let D := fullMaps a η
  let Y := fullZ a η × V K
  let R : FullOutput a η →ₗ[K] (Y → K) := LinearMap.pi fun p =>
    (dotProductBilin K K p.2).comp (LinearMap.applyₗ p.1)
  have inj : Function.Injective R := by
    intro P Q h
    apply LinearMap.ext
    intro z
    funext j
    have e : Pi.single j 1 ⬝ᵥ P z = Pi.single j 1 ⬝ᵥ Q z :=
      congrFun h (z, Pi.single j 1)
    simpa using e
  let T : Dual K D →ₗ[K] (Y → K) := LinearMap.pi fun p =>
    LinearMap.applyₗ (⟨_,full_in p.1.property p.2⟩ : D)
  have sub : (planeValues a η).map R ≤ T.range := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply iSup_le
    intro r
    rintro _ ⟨x,rfl⟩
    refine ⟨(dotProductBilin K K x).comp (evalAt D r), ?_⟩
    funext p
    change x ⬝ᵥ (realize a η p.1 r *ᵥ p.2) = p.2 ⬝ᵥ (x ᵥ* realize a η p.1 r)
    rw [dotProduct_mulVec,dotProduct_comm]
  have low := (Submodule.finrank_mono sub).trans (LinearMap.finrank_range_le T)
  rw [Subspace.dual_finrank_eq,← LinearMap.range_domRestrict,
    LinearMap.finrank_range_of_inj (fun u v h => Subtype.ext (inj h))] at low
  exact low

theorem full_count [IsAlgClosed K] (rect : RectBound K 3 33) (rd : Ready a η J R f)
    (hr : Fintype.card I = 39) (small : finrank K (D3 a η J) ≤ 4)
    (high : 1 ≤ finrank K (fullZ a η)) :
    finrank K (fullZ a η) + 4 ≤ 3 * finrank K (fullMaps a η) :=
  (full_cost rect rd hr small high).trans (Nat.mul_le_mul_left _ (response_to_columns a η))

end
end Length39.Three

#print axioms Length39.Three.full_count
