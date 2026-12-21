module

public import PencilChain

@[expose] public section

/-! Coordinates for a pencil. -/
namespace Square39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K : Type*} [Field K]

structure Blocks (d e : RowMap K) where
  P : P3 K ≃ₗ[K] P3 K
  C : V K ≃ₗ[K] V K
  left : ∀ x : V K, d (C x) = P ![x 1,x 2,x 3]
  right : ∀ x : V K, e (C x) = P ![x 0,x 1,x 2]

theorem blocks_of_chain (d e : RowMap K) (h : Chain d e) : Nonempty (Blocks d e) := by
  let P : End K (P3 K) :=
    { toFun := fun a => a 0 • h.p + a 1 • h.q + a 2 • h.r
      map_add' := by intros;simp only [Pi.add_apply,add_smul];abel
      map_smul' := by intros;simp only [Pi.smul_apply,smul_eq_mul,smul_add,mul_smul,
        RingHom.id_apply] }
  let C : End K (V K) :=
    { toFun := fun a => a 0 • h.w + a 1 • h.x + a 2 • h.y + a 3 • h.z
      map_add' := by intros;simp only [Pi.add_apply,add_smul];abel
      map_smul' := by intros;simp only [Pi.smul_apply,smul_eq_mul,smul_add,mul_smul,
        RingHom.id_apply] }
  have ps : Function.Surjective P := by
    intro v
    obtain ⟨i,j,k,hv⟩ := h.span v
    exact ⟨![i,j,k],hv.symm⟩
  have cs : Function.Surjective C := by
    intro v
    obtain ⟨i,j,k,hv⟩ := h.span (d v)
    have h0 : v - (i • h.x+j • h.y+k • h.z) ∈ d.ker := by
      rw [LinearMap.mem_ker,map_sub,map_add,map_add,map_smul,map_smul,map_smul,
        h.dx,h.dy,h.dz,hv,sub_self]
    rw [h.ker] at h0
    obtain ⟨l,hl⟩ := Submodule.mem_span_singleton.mp h0
    refine ⟨![l,i,j,k],?_⟩
    change l • h.w + i • h.x + j • h.y + k • h.z = v
    rw [hl]
    abel
  have dw : d h.w = 0 := by
    apply LinearMap.mem_ker.mp
    rw [h.ker]
    exact Submodule.subset_span (by simp)
  refine ⟨⟨LinearEquiv.ofBijective P ⟨LinearMap.injective_iff_surjective.mpr ps,ps⟩,
    LinearEquiv.ofBijective C ⟨LinearMap.injective_iff_surjective.mpr cs,cs⟩,?_,?_⟩⟩
  · intro x
    change d (x 0 • h.w + x 1 • h.x + x 2 • h.y + x 3 • h.z) =
      x 1 • h.p + x 2 • h.q + x 3 • h.r
    simp only [map_add,map_smul,dw,h.dx,h.dy,h.dz,smul_zero,zero_add]
  · intro x
    change e (x 0 • h.w + x 1 • h.x + x 2 • h.y + x 3 • h.z) =
      x 0 • h.p + x 1 • h.q + x 2 • h.r
    simp only [map_add,map_smul,h.ew,h.ex,h.ey,h.ez,smul_zero,add_zero]

theorem canonical_blocks [IsAlgClosed K] (D E : ColMap K) (h : two_regular D E) :
    Nonempty (Blocks (transposeColumn D) (transposeColumn E)) := by
  obtain ⟨ch⟩ := make_chain _ _ (transpose_regular D E h)
  exact blocks_of_chain _ _ ch

end
end Square39
