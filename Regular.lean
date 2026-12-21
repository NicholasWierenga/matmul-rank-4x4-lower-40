module

public import Rank36

@[expose] public section

/-! Normalize after choosing a column outside every proper image of Vᵢ. -/
namespace Projection44
open Matrix Module MMRank
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

def regular (η : V K) : Prop :=
  ∀ i, η ∈ (a.V i).mulVecLin.range → Function.Injective (a.V i).mulVecLin

theorem choose_regular [Infinite K] (hn : a.toCoefficients.NonzeroTerms) :
    ∃ b : Square K I, ∃ η : V K,
      η ≠ 0 ∧ MatrixColumnGeneric b.U η ∧ regular b η ∧
      (∀ i, b.V i ≠ 0) ∧ (1 : I → K) ∈ Rank344.M b η ∧
      ∀ m ∈ Rank344.M b η, ∀ y ∈ B0 b η, m*y = 0 → m = 0 ∨ y = 0 := by
  classical
  obtain ⟨f,hf,good⟩ := polynomial_open_matrixSubspaceGeneric
    (fun _ : Unit => (1 : M4 K)) (fun i => (a.V i).mulVecLin.range)
  obtain ⟨g,hg,hcol⟩ := a.polynomial_open_supported_columns_with hn (by decide)
    (fun _ : Unit => f) (fun _ => hf)
  obtain ⟨η,hηg⟩ := exists_eval_all_ne_zero (fun _ : Unit => g) (fun _ => hg)
  obtain ⟨hη,hgen,ha,hb,hfull,he⟩ := hcol η (hηg ())
  have hreg : regular a η := by
    intro i hi
    apply LinearMap.injective_iff_surjective.mpr
    intro x
    have h := good η (he ()) i () (by simpa only [one_mulVec] using hi) x
    rw [one_mulVec] at h
    exact LinearMap.mem_range.mp h
  obtain ⟨u,core,hF⟩ := a.exists_rescale_normalized_hyperplane_of_supported
    hn η hη hgen ha hb hfull
  have h1 := core.one_mem
  have hnz := core.restricted_nz
  rw [hF] at h1 hnz
  refine ⟨a.rescale u,η,hη,?_,hreg,fun i => (hn i).2.1,h1,hnz⟩
  exact (matrixColumnGeneric_smul_iff a.U (fun i => ((u i)⁻¹ : Kˣ).val)
    (fun i => Units.ne_zero _) η).mpr hgen

end
end Projection44
