module

public import Injection334

@[expose] public section

/-! The two-dimensional growing section contains no invariant line.
It equals the whole kernel of evaluation at its annihilating argument. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Alg K I) (η : P K)

theorem section_no_point (w : Window a η) (u : P K) (G : Set I) (g : Growing a η u G)
    (y : I → K) (hy : y ∈ coordinateSection K (E a η) G)
    (pt : IsPointWord (M a η) y) : False := by
  obtain ⟨d,supp,hd⟩ := g.image
  let S₀ := coordinateSection K (E a η) G
  have dim : finrank K S₀ = 2 := (section_dim a η G).symm.trans g.dim
  have md (m) (hm : m ∈ M a η) : m*d ∈ S₀ := by
    unfold S₀
    rw [← hd]
    exact ⟨m,hm,rfl⟩
  have dmem : d ∈ S₀ := by simpa using md 1 w.one
  have my (m) (hm : m ∈ M a η) : m*y ∈ Submodule.span K {y} := by
    obtain ⟨c,hc⟩ := pt.2 m hm
    exact Submodule.mem_span_singleton.mpr ⟨c,hc.symm⟩
  have dn : d ∉ Submodule.span K {y} := by
    intro h
    obtain ⟨c,he⟩ := Submodule.mem_span_singleton.mp h
    have sub : S₀ ≤ Submodule.span K {y} := by
      unfold S₀
      rw [← hd]
      rintro _ ⟨m,hm,rfl⟩
      change m*d ∈ _
      rw [← he,mul_smul_comm]
      exact Submodule.smul_mem _ _ (my m hm)
    have d := Submodule.finrank_mono sub
    rw [dim,finrank_span_singleton pt.1] at d
    omega
  have sy := (Submodule.span_singleton_le_iff_mem _ _).mpr hy
  have both : Submodule.span K {y} ⊔ Submodule.span K {d} = S₀ := by
    apply Submodule.eq_of_le_of_finrank_le
      (sup_le sy ((Submodule.span_singleton_le_iff_mem _ _).mpr dmem))
    rw [Submodule.finrank_sup_span_singleton dn,finrank_span_singleton pt.1,dim]
  apply g.unstable
  apply Submodule.mul_le.mpr
  intro m hm x hx
  change x ∈ S₀ at hx
  rw [← both] at hx
  obtain ⟨_,hy',_,hd',rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hy'
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hd'
  rw [mul_add,mul_smul_comm,mul_smul_comm]
  exact S₀.add_mem (S₀.smul_mem _ (sy (my m hm))) (S₀.smul_mem _ (md m hm))

variable [IsAlgClosed K] (w : Window a η)
  (growth : finrank K (E a η) = finrank K (D a η) + 1)
  (u : P K) (G : Set I) (g : Growing a η u G)
include w growth g

theorem atom_off_plane (t : a.PhysicalAtom) : firstAt a t u ≠ 0 := by
  intro h
  let Y := H a η ⊓ (LinearMap.applyₗ u).ker
  have low : sectionMaps a η G ≤ Y := le_inf (section_sub a η G) (fun _ hc => g.eval _ hc)
  have high := evaluation_kernel a η w growth u g.nonzero Y inf_le_left (fun C hc => hc.2)
  have eq := Submodule.eq_of_le_of_finrank_le low (high.trans_eq g.dim.symm)
  have pt := t.isPointWord η w.nonzero w.one
  have hm : rowLinearEquiv t.test ∈ Y := by
    refine ⟨⟨_,point_mem a η w.one _ pt,rfl⟩,?_⟩
    change rowLinearEquiv t.test u = 0
    rw [rowLinearEquiv_apply,Matrix.vecMulLinear_apply,ExactAlgorithm.PhysicalAtom.test,
      vecMul_vecMulVec,show u ⬝ᵥ t.first = 0 from h,zero_smul]
  rw [← eq] at hm
  obtain ⟨C,hC,he⟩ := hm
  have ec : C = t.test := rowLinearEquiv.injective he
  subst C
  exact section_no_point a η w u G g _ hC pt

omit growth [IsAlgClosed K] in
theorem global_zero :
    ∃ x : P K, Growing a η x G ∧ ∀ i ∈ G, x ᵥ* a.U i = 0 := by
  obtain ⟨d,supp,img⟩ := g.image
  have hd : d ∈ D a η := by
    rw [mem_conductor]
    intro m h
    apply mul_conductor_le (M a η) _
    apply (mem_coordinateSection.mp (show m*d ∈ coordinateSection K (E a η) G by
      rw [← img]
      exact ⟨m,h,rfl⟩)).1
  obtain ⟨L,dl,cols,_⟩ := a.conductor_support_stationary_columns η w.nonzero w.gen ⟨d,hd⟩
  change finrank K L = finrank K ((M a η).map (LinearMap.mulRight K d)) at dl
  rw [img,← section_dim,g.dim] at dl
  obtain ⟨x,xn,ann⟩ := plane_argument L dl
  have col (i) (h : i ∈ G) : (a.U i).transpose ∈ matricesInto (S := Fin 3) L :=
    cols i (by rwa [supp] at h)
  have zero (i) (hi : i ∈ G) : x ᵥ* a.U i = 0 := ann 3 _ (col i hi)
  refine ⟨x,⟨xn,g.card,?_,?_,g.dim,g.word_rank,g.image,g.unstable⟩,zero⟩
  · intro i hi
    change trace (a.U i * vecMulVec η x) = 0
    rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_mulVec,zero i hi,zero_dotProduct]
  rintro _ ⟨C,hC,rfl⟩
  have hc : C ∈ a.toCoefficients.supportedTests G :=
    (Coefficients.mem_supportedTests _ _ _).mpr (mem_coordinateSection.mp hC).2
  change rowLinearEquiv C x = 0
  rw [rowLinearEquiv_apply,Matrix.vecMulLinear_apply]
  exact ann 4 C (a.supportedTests_columns L G col ⟨C,hc⟩)

end
end Rank334

#print axioms Rank334.atom_off_plane
#print axioms Rank334.global_zero
