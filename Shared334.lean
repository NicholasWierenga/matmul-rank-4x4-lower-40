module

public import AxisMix334

@[expose] public section

/-! If a rank-two coefficient drops rank at a fixed pencil member F,
its axis belongs to a fixed plane. One nonzero alternating test then
annihilates all such coefficient pairs. -/
namespace Rank334
open MMRank Matrix Module Rank344
noncomputable section
variable {K I : Type*} [Field K] [Fintype I] [IsAlgClosed K]
variable (L : PencilSpace K) (F : Col K) (hf : F ∈ L.space) (fn : F ≠ 0)
include hf fn

theorem avoids_plane :
    ∃ E ∈ L.space, ∃ x : P K, x ≠ 0 ∧ ∀ y, E y ∈ F.range → x ⬝ᵥ y = 0 := by
  have nz : F.range ≠ ⊥ := fun h => fn (LinearMap.range_eq_bot.mp h)
  obtain ⟨E,he,v,hv⟩ : ∃ E ∈ L.space, ∃ v, E v ∉ F.range := by
    by_contra! h
    exact L.no_stable F.range nz F hf fn le_rfl (fun v _ E he => h E he v)
  obtain ⟨f,fn',sub⟩ := Submodule.exists_le_ker_of_notMem
    (show v ∉ F.range.comap E from hv)
  let x := (dotProductEquiv K (Fin 3)).symm f
  have eq (y) : x ⬝ᵥ y = f y := DFunLike.congr_fun
    ((dotProductEquiv K (Fin 3)).apply_symm_apply f) y
  have xn : x ≠ 0 := by
    intro z
    apply fn'
    rw [← eq,z,zero_dotProduct]
  exact ⟨E,he,x,xn,fun y hy => (eq y).trans (LinearMap.mem_ker.mp (sub hy))⟩

theorem shared_zero (a : Alg K I) (h : Dense (Chosen a L 3)) :
    ∃ x : P K, x ≠ 0 ∧ ∀ i, Both a i →
      (∀ t, finrank K (mix a i t F).range ≤ 1) → ∀ D ∈ L.space, mix a i x D = 0 := by
  obtain ⟨E,he,x,xn,hx⟩ := avoids_plane L F hf fn
  refine ⟨x,xn,?_⟩
  intro i b drop D hd
  obtain ⟨v,r⟩ := has_axis a L i h b
  obtain ⟨t,ht⟩ := exists_dotProduct_eq_one _ r.nonzero
  have low := drop t
  rw [axis_range a L i v r t ht F hf] at low
  have defect : (rowMap F (a.V i)).range ≠ (a.V i).mulVecLin.range := by
    intro eq
    rw [eq,show finrank K (a.V i).mulVecLin.range = 2 from b.right] at low
    omega
  have hv : E v ∈ F.range := rank_drop L (a.V i) F hf fn defect (r.missing E he)
  exact axis_zero a L i v r D hd x (hx v hv)

end
end Rank334

#print axioms Rank334.shared_zero
