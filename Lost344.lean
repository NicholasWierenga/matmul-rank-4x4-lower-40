module

public import NoFive344

@[expose] public section

/-! Eighteen dual dimensions force a rank-three evaluation with
one missing test. Its row line lies in the response kernel. -/
namespace Rect33.Eighteen
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I] {a : Rect K I} {η : V K}

variable [IsAlgClosed K] (hr : Fintype.card I = 32) (n : Normal a η)
    (z : 7 ≤ finrank K (Z a η)) (four : finrank K (planeValues a η) = 4)
    (dim : finrank K (dualTest a η).range = 18)
include hr n z four dim

theorem outside_generator :
    ∃ i : I, dualTest a η (Pi.single i 1) ∉ origin a η := by
  by_contra! all
  have sub : (dualTest a η).range ≤ origin a η := by
    rintro _ ⟨x,rfl⟩
    have e : x = ∑ i, x i • Pi.single i 1 := by
      funext i
      simp [Pi.single_apply]
    rw [e,map_sum]
    exact Submodule.sum_mem _ fun i _ => by rw [map_smul];exact Submodule.smul_mem _ _ (all i)
  have r := Submodule.finrank_mono sub
  rw [origin_size hr n z,four,dim] at r
  omega

theorem lost_direction :
    ∃ u : Three K, u ≠ 0 ∧
      a.toCoefficients.supportedTests (missing a η u) ≠ ⊥ := by
  obtain ⟨i,hi⟩ := outside_generator hr n z four dim
  have mn : labelForm a η i ≠ 0 := by
    obtain ⟨r,hr⟩ := a.exists_normalizing_row η n.nonzero n.one
    exact fun e => zero_ne_one (by rw [← hr i];exact DFunLike.congr_fun e.symm r)
  have d := Five.hyperplane_dim _ mn
  rw [show finrank K (Three K) = 3 by simp [Three]] at d
  obtain ⟨u,hu,un,drop⟩ := drop_four four (labelForm a η i).ker (by omega)
  refine ⟨u,un,?_⟩
  intro bot
  apply hi
  refine exact_gap hr n z u un (by rw [bot,finrank_bot];omega) _
    ⟨Pi.single i 1,rfl⟩ ?_
  apply LinearMap.ext
  intro x
  rw [generator,LinearMap.mem_ker.mp hu,zero_smul]
  rfl

theorem lost_row :
    ∃ u : Three K, ∃ b : V K, u ≠ 0 ∧ b ≠ 0 ∧
      b ∈ a.toCoefficients.supportedTestImage (missing a η u) := by
  obtain ⟨u,un,ne⟩ := lost_direction hr n z four dim
  have pos := Submodule.one_le_finrank_iff.mpr ne
  have k := a.supportedTests_capacity ⊤ (missing a η u)
    (fun _ _ => (mem_matricesInto _ _).mpr le_top)
  have non : a.toCoefficients.supportedTestImage (missing a η u) ≠ ⊥ := by
    intro h
    rw [h,finrank_bot,mul_zero] at k
    omega
  obtain ⟨b,hb,bn⟩ := (a.toCoefficients.supportedTestImage (missing a η u)).ne_bot_iff.mp non
  exact ⟨u,b,un,bn,hb⟩

end
end Rect33.Eighteen

#print axioms Rect33.Eighteen.lost_row

