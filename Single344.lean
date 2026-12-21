module

public import Limited344

@[expose] public section

/-! At most one test is missing at any nonzero first direction. -/
namespace Rect33
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
open scoped Classical
variable (a : Rect K I) (η : V K)

theorem full_support [Infinite K] (G : Set I)
    (low : 1 ≤ finrank K (a.toCoefficients.supportedTests G)) :
    ∃ C ∈ a.toCoefficients.supportedTests G,
      a.toCoefficients.supportedTests G ≤ a.toCoefficients.supportedTests (support a C) := by
  let X := a.toCoefficients.supportedTests G
  let Y := X.map a.toCoefficients.gamma
  let J := {i | active Y i}
  have dim : finrank K Y = finrank K X :=
    (Submodule.equivMapOfInjective _ a.gamma_injective _).finrank_eq.symm
  obtain ⟨_,⟨C,hC,rfl⟩,_,live⟩ := live_element Y J (by rw [dim];exact low) (fun _ hi => hi)
  refine ⟨C,hC,?_⟩
  intro B hb
  apply (Coefficients.mem_supportedTests _ _ _).mpr
  intro i hi
  exact by_contra fun hn => hi (live i ⟨_,⟨B,hb,rfl⟩,hn⟩)

variable [IsAlgClosed K] (hr : Fintype.card I = 32) (n : Normal a η)
    (z : 7 ≤ finrank K (Z a η)) (safe : GenericDeletion a η)
include hr n z safe

theorem one_off (u : Three K) (un : u ≠ 0) (J : Set I)
    (zero : ∀ i ∈ J, rectWord a η u i = 0) :
    finrank K (a.toCoefficients.supportedTests J) ≤ 1 := by
  by_contra! big
  obtain ⟨C,hC,sub⟩ := full_support a J (by omega)
  let G := support a C
  have low : 2 ≤ finrank K (a.toCoefficients.supportedTests G) :=
    big.trans_le (Submodule.finrank_mono sub)
  have miss : ∀ i ∈ G, rectWord a η u i = 0 :=
    fun i hi => zero i (support_le a J C hC hi)
  have kr : finrank K (response a η u).ker ≤ 1 := by
    rw [response_kernel]
    have hf : finrank K (coordinateHyperplane η) = 3 := by have := hyper_dim η n.nonzero;omega
    exact capacity _ (a.secondConductorIntoFamily_nz η n.nonzero n.one n.nz)
      (show finrank K (V K) = 4 by simp [V]) hf z u un
  have row := (Submodule.finrank_mono (off_rows a η u G miss)).trans kr
  obtain ⟨d,bound,span⟩ := off_plane a η u G miss hr n un row low
  let R := a.toCoefficients.supportedTestImage G
  have rows : C.vecMulLinear.range ≤ R := le_iSup
    (fun W : a.toCoefficients.supportedTests G => W.val.vecMulLinear.range) ⟨C,sub hC⟩
  have mass : 8 + finrank K (deletedBeta a G).range ≤ G.ncard :=
    weight_mass a G (includeRow R) C rfl span (chart_test R d C rows)
  have small := projected_cap a η u G miss d n un (high_zero hr n z).2
  rw [rank_preserved _ _ (safe G) (by omega)] at small
  exact restoration a G (includeRow R) (projectRow R) hr (chart_id R d).1 small mass

end
end Rect33

#print axioms Rect33.one_off

