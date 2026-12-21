module

public import Balance334

@[expose] public section

/-! For a label of joint ranks (2,2), the preimages of the second
kernel are a single line. This is the normal of the first image plane. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Alg K I) (L : PencilSpace K) (i : I)

structure Both : Prop where
  left : (a.U i).rank = 2
  right : (a.V i).rank = 2

structure Axis (v : P K) : Prop where
  nonzero : v ≠ 0
  image : (a.U i).mulVecLin.range = (dotProductBilin K K v).ker
  missing : ∀ D ∈ L.space, rowMap D (a.V i) v = 0

variable [IsAlgClosed K] (h : Dense (Chosen a L 3)) (b : Both a i)
include h b

theorem same_kernel (D : Col K) (hd : D ∈ L.space)
    (df : (rowMap D (a.V i)).range = (a.V i).mulVecLin.range) :
    (rowMap D (a.V i)).ker = coordinateOrthogonal (a.U i).mulVecLin.range := by
  have dr : finrank K (rowMap D (a.V i)).range = 2 := by rw [df]; exact b.right
  apply Submodule.eq_of_le_of_finrank_le (ker_orth a L h D hd i dr)
  have rk := (rowMap D (a.V i)).finrank_range_add_finrank_ker
  rw [dr,show finrank K (P K) = 3 by simp [P]] at rk
  rw [finrank_coordinateOrthogonal,Fintype.card_fin,show finrank K (a.U i).mulVecLin.range = 2 from b.left]
  omega

theorem has_axis : ∃ v, Axis a L i v := by
  let H := (a.U i).mulVecLin.range
  have d : finrank K H = 2 := b.left
  have dn : coordinateOrthogonal H ≠ ⊥ := Submodule.one_le_finrank_iff.mp (by
    rw [finrank_coordinateOrthogonal,d,Fintype.card_fin])
  obtain ⟨v,hv,vn⟩ := (coordinateOrthogonal H).ne_bot_iff.mp dn
  refine ⟨v,vn,?_,?_⟩
  · have sub : H ≤ (dotProductBilin K K v).ker := fun y hy =>
      (dotProduct_comm v y).trans (show y ⬝ᵥ v = 0 from hv y hy)
    apply Submodule.eq_of_le_of_finrank_le sub
    obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ vn
    have nz : dotProductBilin K K v ≠ 0 := by
      intro e
      have bad : v ⬝ᵥ x = 0 := DFunLike.congr_fun e x
      rw [dotProduct_comm,hx] at bad
      exact one_ne_zero bad
    have dim := Module.Dual.finrank_ker_add_one_of_ne_zero nz
    rw [show finrank K (P K) = 3 by simp [P]] at dim
    rw [d]
    omega
  obtain ⟨D,hd,dn,df,E,he,en,ef⟩ := full_pair L (a.V i)
  have hD : rowMap D (a.V i) v = 0 := by
    rw [← LinearMap.mem_ker,same_kernel a L i h b D hd df]
    exact hv
  have hE : rowMap E (a.V i) v = 0 := by
    rw [← LinearMap.mem_ker,same_kernel a L i h b E he ef]
    exact hv
  intro F hf
  rw [← L.total D E hd dn he en] at hf
  obtain ⟨_,hr,_,hs,rfl⟩ := Submodule.mem_sup.mp hf
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hr
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hs
  change (a.V i).mulVecLin (r • D v + s • E v) = 0
  rw [map_add,map_smul,map_smul,show (a.V i).mulVecLin (D v) = 0 from hD,
    show (a.V i).mulVecLin (E v) = 0 from hE,smul_zero,smul_zero,zero_add]

end
end Rank334

#print axioms Rank334.has_axis
