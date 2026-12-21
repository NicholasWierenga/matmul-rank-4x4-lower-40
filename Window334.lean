module

public import Strict334

@[expose] public section

/-! Choose a generic hyperplane and unit normalization for the hypothetical
length-26 case. All inequalities in the resulting window are unconditional. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]

theorem normalize [Infinite K] (a : Alg K I) (hn : a.toCoefficients.NonzeroTerms) :
    ∃ η : P K, ∃ u : I → Kˣ, Normal (a.rescale u) η ∧ Regular (a.rescale u) η := by
  classical
  let F := fun i => (a.V i).mulVecLin.range
  obtain ⟨f,hf,good⟩ := polynomial_open_matrixSubspaceGeneric
    (fun _ : Unit => (1 : Matrix (Fin 3) (Fin 3) K)) F
  obtain ⟨g,hg,hcol⟩ := a.polynomial_open_supported_columns_with hn (by decide)
    (fun _ : Unit => f) (fun _ => hf)
  obtain ⟨y,hy⟩ := exists_eval_all_ne_zero (fun _ : Unit => g) (fun _ => hg)
  obtain ⟨hη,hgen,ha,hb,hfull,he⟩ := hcol y (hy ())
  have hreg : Regular a y := by
    intro i hi x
    have h := good y (he ()) i () (by rw [one_mulVec]; exact hi) x
    rw [one_mulVec] at h
    exact LinearMap.mem_range.mp h
  obtain ⟨u,core,hF⟩ := a.exists_rescale_normalized_hyperplane_of_supported
    hn y hη hgen ha hb hfull
  have h1 := core.one_mem
  have hnz := core.restricted_nz
  rw [hF] at h1 hnz
  let scale := fun i => ((u i)⁻¹ : Kˣ).val
  have hn0 : ∀ i, scale i ≠ 0 := fun _ => Units.ne_zero _
  exact ⟨y,u,⟨hη,(matrixColumnGeneric_smul_iff a.U scale hn0 y).mpr hgen,h1,hnz⟩,hreg⟩

structure Window (a : Alg K I) (η : P K) : Prop extends Normal a η where
  regular : Regular a η
  length : Fintype.card I = 26
  low : 8 ≤ finrank K (D a η) + finrank K (Z a η)
  zlow : 2 ≤ finrank K (Z a η)
  zhigh : finrank K (Z a η) ≤ 4
  dlow : 4 ≤ finrank K (D a η)
  de : finrank K (D a η) ≤ finrank K (E a η)
  ehigh : finrank K (E a η) ≤ 6

theorem window [IsAlgClosed K] (a : Alg K I) (hr : Fintype.card I = 26)
    (hn : a.toCoefficients.NonzeroTerms) :
    ∃ η : P K, ∃ u : I → Kˣ, Window (a.rescale u) η := by
  obtain ⟨η,u,n,r⟩ := normalize a hn
  obtain ⟨dz,zt,dl,de,_⟩ := sharpened (a.rescale u) η hr n
  have et := strict (a.rescale u) η hr n r
  exact ⟨η,u,⟨n,r,hr,dz,by omega,zt,dl,de,et⟩⟩

end
end Rank334

#print axioms Rank334.window
